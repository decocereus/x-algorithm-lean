import Ranking

/-!
# Machine arithmetic for the public weighted ranker

Ranking.lean works over exact rationals. The Rust source computes in IEEE binary64. This file
connects the two for xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122.

Lean 4.37.1 defines `Float` addition, multiplication, division and comparison through the
bit-level `Float.Model`, so its kernel can compute and prove facts about them. No axiom beyond
Lean's standard three is used. The remaining trust, stated in notes/Numerics.md, is that
`Float.Model` and the compiled Rust operations both implement IEEE binary64 with
round-to-nearest-even, that the transcription below matches the linked source, and that `powf`
returns the correctly rounded power of one half.

Source map
* weighted terms and sum: xai-value-model/scoring.rs:59-73, 120-278
* offset: xai-value-model/scoring.rs:316-325 and weights.rs:53-86
* author index, diversity and network factors: xai-value-model/scoring.rs:21-27, 338-370, 400-434
* cold-start sort by `total_cmp`: xai-value-model/scoring.rs:446-463
* published values: vm-ranker/params.rs
* descending selector sort: candidate-pipeline/selector.rs:70-105
* conversation filter: home-mixer/filters/dedup_conversation_filter.rs:22-37
* f32 narrowing: home-mixer/scored_posts_server.rs:119
* ad thinning floor: home-mixer/ads/user_load.rs:210-228
-/
namespace ForYou.Numerics
open Float.Model Float.Model.UnpackedFloat
set_option maxHeartbeats 2000000

/-! ## 1. Binary64 rounding, proved against Lean's bit-level model -/

/-- Powers of two over the rationals. -/
def two (e : Int) : Rat := (2 : Rat) ^ e

theorem two_pos (e : Int) : 0 < two e := Rat.zpow_pos (by decide)

theorem two_add (a b : Int) : two (a + b) = two a * two b := Rat.zpow_add (by decide) a b

theorem two_nat (n : Nat) : two n = ((2 ^ n : Nat) : Rat) := by
  unfold two; rw [Rat.zpow_natCast]; simp

theorem two_succ (e : Int) : two (e + 1) = 2 * two e := by
  rw [two_add]; have : two 1 = 2 := by decide +kernel
  grind

theorem two_le {a b : Int} (h : a ≤ b) : two a ≤ two b := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    have h2 := two_succ (a + n)
    have := two_pos (a+n)
    have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by omega
    rw [e]; grind

/-- `mantissa + residual bits` describes the exact number `y`. -/
def Describes (em : ExtendedMantissa) (y : Rat) : Prop :=
  match em.roundBit, em.stickyBit with
  | false, false => y = em.mantissa
  | false, true => (em.mantissa : Rat) < y ∧ 2 * y < 2 * em.mantissa + 1
  | true, false => 2 * y = 2 * em.mantissa + 1
  | true, true => 2 * (em.mantissa : Rat) + 1 < 2 * y ∧ y < em.mantissa + 1

theorem describes_shift (em : ExtendedMantissa) (y : Rat) (h : Describes em y) :
    Describes em.shiftRightOne (y / 2) := by
  obtain ⟨m, r, s⟩ := em
  have hm : m = 2 * (m / 2) + m % 2 := by omega
  have hc : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) + ((m % 2 : Nat) : Rat) := by
    exact_mod_cast congrArg (Nat.cast (R := Rat)) hm
  have hy : y = 2 * (y / 2) := by grind
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h0 <;> rw [h0] at hc <;>
    cases r <;> cases s <;>
    simp [Describes, ExtendedMantissa.shiftRightOne, h0] at h ⊢ <;> grind

theorem describes_shiftn (em : ExtendedMantissa) (y : Rat) (n : Nat) (h : Describes em y) :
    Describes (em >>> n) (y / ((2 ^ n : Nat) : Rat)) := by
  change Describes (n.repeat _ em) _
  induction n with
  | zero => have e : y / ((2 ^ 0 : Nat) : Rat) = y := by grind
            rw [e]; exact h
  | succ n ih =>
    have := describes_shift _ _ ih
    simp only [Nat.repeat]
    have e : y / ((2 ^ (n+1) : Nat) : Rat) = y / ((2 ^ n : Nat) : Rat) / 2 := by
      have hp : (0:Rat) < ((2 ^ n : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos n
      rw [Nat.pow_succ, Rat.natCast_mul]; grind
    rw [e]; exact this

theorem shiftn_mantissa (em : ExtendedMantissa) (n : Nat) : (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  change (n.repeat _ em).mantissa = _
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => simp only [Nat.repeat, ExtendedMantissa.shiftRightOne, ih]
                 rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem rounded_near (em : ExtendedMantissa) (y : Rat) (h : Describes em y) :
    2 * (em.roundedMantissa : Rat) ≤ 2 * y + 1 ∧ 2 * y ≤ 2 * (em.roundedMantissa : Rat) + 1 ∧
    em.mantissa ≤ em.roundedMantissa ∧ em.roundedMantissa ≤ em.mantissa + 1 ∧
    (em.mantissa : Rat) ≤ y := by
  obtain ⟨m, r, s⟩ := em
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h0 <;> cases r <;> cases s <;>
    simp [Describes, ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, h0] at h ⊢ <;> grind


abbrev B := Format.binary64
def tgt (m : Nat) (e : Int) : Int := B.targetExponent (totalExponent m e)

theorem tgt_eq (m : Nat) (e : Int) : tgt m e = max ((m.log2 : Int) + e - 52) (-1074) := by
  simp only [tgt, Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
  have : (2:Int)^(11-1) = 1024 := by decide
  simp only [this]; omega

/-- Finite unpacked value in IEEE canonical form (overflow not yet considered). -/
def Canon (m : Nat) (e : Int) : Prop :=
  0 < m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ (2 ^ 52 ≤ m ∨ e = -1074)

theorem log2_bounds {m : Nat} (h : 0 < m) : 2 ^ m.log2 ≤ m ∧ m < 2 ^ (m.log2 + 1) :=
  ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

theorem log2_lt53 {m : Nat} (h : 0 < m) (h2 : m < 2 ^ 53) : m.log2 ≤ 52 := by
  have := (Nat.log2_lt (n := m) (k := 53) (by omega)).2 h2
  omega

theorem canon_tgt {m : Nat} {e : Int} (h : Canon m e) : tgt m e = e := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hl := log2_lt53 h0 h1
  rw [tgt_eq]
  rcases h3 with h3 | h3
  · have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).2 h3
    omega
  · omega

def uval : UnpackedFloat → Rat
  | .finite .positive m e _ => m * two e
  | .finite .negative m e _ => -(m * two e)
  | _ => 0

def UOk : UnpackedFloat → Prop
  | .zero _ => True
  | .finite _ m e _ => Canon m e
  | _ => False

theorem mk_finite (s : Sign) (a b : Nat) (e f : Int) (hab : a = b) (hb : 0 < b) (hef : e = f) :
    (if h : a = 0 then UnpackedFloat.zero s else .finite s a e (Nat.pos_of_ne_zero h)) =
      .finite s b f hb := by
  subst hab hef; rw [dite_eq_right (by omega)]

/-- Core of the refinement: rounding an exactly described magnitude. -/
theorem round_core (s : Sign) (M : Nat) (e : Int) (acc : Accuracy) (y : Rat)
    (hy : Describes (ExtendedMantissa.ofMantissaAndAccuracy M acc) y)
    (hT : e ≤ tgt M e) (hM : 0 < M ∨ tgt M e = -1074) :
    ∃ R : Nat, R ≤ 2 ^ 53 ∧
      UOk (roundWithAccuracy B s M e acc) ∧
      uval (roundWithAccuracy B s M e acc) =
        (match s with | .positive => (R * two (tgt M e) : Rat) | .negative => -(R * two (tgt M e))) ∧
      2 * (R * two (tgt M e)) ≤ 2 * (y * two e) + two (tgt M e) ∧
      2 * (y * two e) ≤ 2 * (R * two (tgt M e)) + two (tgt M e) ∧
      (tgt M e = -1074 ∨ two (tgt M e + 52) ≤ y * two e) := by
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
  have hlt : em1.mantissa < 2 ^ 53 := by
    rw [hmant, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add]
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0]; exact Nat.two_pow_pos _
    · exact Nat.lt_of_lt_of_le (log2_bounds h0).2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hge : T = -1074 ∨ 2 ^ 52 ≤ em1.mantissa := by
    rcases hM with h0 | h0
    · by_cases hc : T = -1074
      · exact .inl hc
      · right
        rw [hmant, Nat.le_div_iff_mul_le (Nat.two_pow_pos n), ← Nat.pow_add]
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (log2_bounds h0).1
    · exact .inl h0
  obtain ⟨r1, r2, r3, r4, r5⟩ := rounded_near em1 _ hd
  have hpT := two_pos T
  generalize hR : em1.roundedMantissa = R at *
  have hR53 : R ≤ 2 ^ 53 := by omega
  have hTmin : -1074 ≤ T := by omega
  refine ⟨R, hR53, ?_⟩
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
  have hbig : T = -1074 ∨ two (T + 52) ≤ y * two e := by
    rcases hge with h | h
    · exact .inl h
    · right
      have h1 : ((2 ^ 52 : Nat) : Rat) ≤ (em1.mantissa : Rat) := by exact_mod_cast h
      have h2 : ((2 ^ 52 : Nat) : Rat) ≤ y / ((2 ^ n : Nat) : Rat) := Rat.le_trans h1 r5
      have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hpT)
      rw [hx, two_add, show two 52 = ((2 ^ 52 : Nat) : Rat) from two_nat 52]; grind
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · subst h0
    have : roundWithAccuracy B s M e acc = .zero s := by
      rw [hround, hs2]; simp [shiftn_mantissa]
    rw [this]
    refine ⟨trivial, ?_, hy'.1, hy'.2, hbig⟩
    cases s <;> simp [uval] <;> grind
  · rcases Nat.lt_or_ge R (2 ^ 53) with h1 | h1
    · have hl := log2_lt53 h0 h1
      have hz : (tgt R T - T).toNat = 0 := by rw [tgt_eq]; omega
      have : roundWithAccuracy B s M e acc = .finite s R T h0 := by
        rw [hround, hs2, hz]
        exact mk_finite _ _ _ _ _ (by rw [shiftn_mantissa]; simp) h0 (by simp)
      rw [this]
      refine ⟨⟨h0, h1, hTmin, by omega⟩, ?_, hy'.1, hy'.2, hbig⟩
      cases s <;> simp [uval]
    · have hRe : R = 2 ^ 53 := by omega
      have hl : R.log2 = 53 := by rw [hRe]; exact Nat.log2_two_pow
      have hz : (tgt R T - T).toNat = 1 := by rw [tgt_eq]; omega
      have : roundWithAccuracy B s M e acc = .finite s (2 ^ 52) (T + 1) (by decide) := by
        rw [hround, hs2, hz]
        exact mk_finite _ _ _ _ _ (by rw [shiftn_mantissa, hRe]; decide) (by decide) (by simp)
      rw [this]
      refine ⟨⟨by decide, by decide, by omega, by omega⟩, ?_, hy'.1, hy'.2, hbig⟩
      have hd : (((2 ^ 52 : Nat) : Rat)) * two (T + 1) = (R : Rat) * two T := by
        rw [two_succ, hRe]
        have : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by decide +kernel
        rw [this]; grind
      cases s <;> simp only [uval, hd]


def ab (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- Rationals with a 53-bit significand and exponent at least -1074.
Overflow is handled separately. -/
def Rep (z : Rat) : Prop :=
  ∃ k q : Int, -(2 ^ 53) < k ∧ k < 2 ^ 53 ∧ -1074 ≤ q ∧ z = k * two q

/-- `r` is a nearest representable value to `x`, with the usual error bound. -/
structure Rounds (x r : Rat) : Prop where
  rep : Rep r
  near : ∀ z, Rep z → ab (r - x) ≤ ab (z - x)
  error : ab (r - x) ≤ ab x * two (-53) + two (-1075)

theorem rep_neg {z : Rat} (h : Rep z) : Rep (-z) := by
  obtain ⟨k, q, h1, h2, h3, h4⟩ := h
  exact ⟨-k, q, by omega, by omega, h3, by rw [h4, Rat.intCast_neg]; grind⟩

theorem rounds_neg {x r : Rat} (h : Rounds x r) : Rounds (-x) (-r) := by
  refine ⟨rep_neg h.rep, fun z hz => ?_, ?_⟩
  · have := h.near (-z) (rep_neg hz)
    unfold ab at *; grind
  · have := h.error
    unfold ab at *; grind

theorem rep_nat {R : Nat} {T : Int} (h : R ≤ 2 ^ 53) (hT : -1074 ≤ T) : Rep (R * two T) := by
  rcases Nat.lt_or_ge R (2 ^ 53) with h1 | h1
  · exact ⟨R, T, by omega, by omega, hT, rfl⟩
  · refine ⟨2 ^ 52, T + 1, by decide, by decide, by omega, ?_⟩
    have hR : R = 2 ^ 53 := by omega
    rw [two_succ, hR]
    have : ((2 ^ 53 : Nat) : Rat) = 2 * (((2 ^ 52 : Int)) : Rat) := by decide +kernel
    rw [this]; grind

theorem rounds_of_core {R : Nat} {T : Int} {x : Rat} (hx : 0 ≤ x) (hR : R ≤ 2 ^ 53)
    (hTm : -1074 ≤ T)
    (h1 : 2 * (R * two T) ≤ 2 * x + two T) (h2 : 2 * x ≤ 2 * (R * two T) + two T)
    (h3 : T = -1074 ∨ two (T + 52) ≤ x) : Rounds x (R * two T) := by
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
    · have h3' : two (T + 52) ≤ x := by
        rcases h3 with h | h
        · omega
        · exact h
      have hz : (k : Rat) * two q ≤ two (T + 52) := by
        have a1 : (k : Rat) ≤ two 53 := by
          rw [show two 53 = ((2 ^ 53 : Int) : Rat) by decide +kernel]
          exact_mod_cast Int.le_of_lt k2
        have a2 := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (two_pos q))
        rw [← two_add] at a2
        exact Rat.le_trans a2 (two_le (by omega))
      have g := grid (2 ^ 52)
      have : (((2:Int) ^ 52 : Int) : Rat) * two T = two (T + 52) := by
        rw [two_add, show two 52 = (((2:Int) ^ 52 : Int) : Rat) by decide +kernel]; grind
      rw [this] at g
      unfold ab at *; grind
  · have hhalf : two T = 2 * two (T - 1) := by rw [← two_succ]; congr 1; omega
    have key : two (T - 1) ≤ x * two (-53) + two (-1075) := by
      have p1 := two_pos (-1075)
      have p2 := two_pos (-53)
      rcases h3 with h | h
      · subst h
        have := Rat.mul_nonneg hx (Rat.le_of_lt p2)
        change two (-1075) ≤ _; grind
      · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p2)
        rw [← two_add, show T + 52 + -53 = T - 1 by omega] at this; grind
    have hab : ab x = x := by unfold ab; grind
    rw [hab]; unfold ab; grind

/-! Bit packing. -/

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

theorem unpack_pack_canon {s m e} (hm : 0 < m) (h : Canon m e) (he : e ≤ 971) :
    UnpackedFloat.unpack B (UnpackedFloat.pack B (.finite s m e hm)) = .finite s m e hm := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hl := log2_lt53 h0 h1
  obtain ⟨b, hb⟩ : ∃ b : Nat, (e + B.exponentBias + B.mantissaBitsWithoutImplicit).toNat = b := ⟨_, rfl⟩
  have hbias : (B.exponentBias : Int) = 1023 := by decide
  have hb' : (b : Int) = e + 1075 := by
    rw [hbias] at hb; change (e + 1023 + 52).toNat = b at hb; omega
  have ho : ¬ (2 ^ B.exponentBits ≤ b + 1) := by change ¬ (2048 ≤ b + 1); omega
  unfold UnpackedFloat.pack
  simp only [hb, ho, ite_false]
  have hmb : B.mantissaBits = 53 := by decide
  rw [hmb]
  have hbn : (b % 2 ^ 11 : Nat) = b := Nat.mod_eq_of_lt (by omega)
  by_cases hn : m.log2 + 1 = 53
  · rw [ite_eq_left hn]
    have hm52 : 2 ^ 52 ≤ m := by
      have := (log2_bounds h0).1
      rwa [show m.log2 = 52 by omega] at this
    unfold UnpackedFloat.unpack
    simp only [unpackMantissa_packComponents, unpackExponent_packComponents, sign_roundtrip]
    have e1 : ¬ BitVec.ofNat B.exponentBits b = -1#_ := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      change b % 2 ^ 11 = 2047 at this; omega
    have e2 : ¬ BitVec.ofNat B.exponentBits b = 0#_ := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      change b % 2 ^ 11 = 0 at this; omega
    rw [ite_eq_right e1, ite_eq_right e2]
    apply finite_congr
    · rw [BitVec.toNat_append]
      simp only [BitVec.toNat_ofNat]
      change (1 <<< 52) ||| (m % 2 ^ 52) = m
      rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]; omega
    · simp only [BitVec.toNat_ofNat]
      change ((b % 2 ^ 11 : Nat) : Int) - (1023 + 52) = e
      rw [hbn]; omega
  · rw [ite_eq_right hn]
    have hlt : m < 2 ^ 52 := (Nat.log2_lt (by omega)).1 (by omega)
    have hee : e = -1074 := by omega
    unfold UnpackedFloat.unpack
    simp only [unpackMantissa_packComponents, unpackExponent_packComponents, sign_roundtrip]
    have e1 : ¬ (0#B.exponentBits) = -1#_ := by decide
    have hmod : m % 2 ^ 52 = m := Nat.mod_eq_of_lt hlt
    have e3 : ¬ BitVec.ofNat B.mantissaBitsWithoutImplicit m = 0#_ := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      change m % 2 ^ 52 = 0 at this; omega
    rw [ite_eq_right e1, ite_true, dite_eq_right e3]
    apply finite_congr
    · simp only [BitVec.toNat_ofNat]; exact hmod
    · change (0 : Int) - (1023 + 52) + 1 = e; omega

/-- Every bit pattern decodes to NaN, an infinity, a zero or a canonical number. -/
theorem unpack_ok (b : BitVec B.numBits) :
    UOk (UnpackedFloat.unpack B b) ∨ (∃ s, UnpackedFloat.unpack B b = .infinity s) ∨ UnpackedFloat.unpack B b = .notANumber := by
  unfold UnpackedFloat.unpack
  have hb := (unpackExponent b).isLt
  have hm := (unpackMantissa b).isLt
  change (unpackExponent b).toNat < 2 ^ 11 at hb
  change (unpackMantissa b).toNat < 2 ^ 52 at hm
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
      have hv : (1#1 ++ unpackMantissa b).toNat = 2 ^ 52 + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append]
        change (1 <<< 52) ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
      refine ⟨by omega, by omega, ?_, .inl (by omega)⟩
      change -1074 ≤ ((unpackExponent b).toNat : Int) - (1023 + 52)
      omega


/-! Lifting to `Float` operations. -/

/-- The rational denoted by a finite float (infinities and NaN map to 0). -/
def val (a : Float) : Rat := uval a.toModel.unpack

theorem fin_ok {a : Float} (h : a.isFinite = true) : UOk a.toModel.unpack := by
  rcases unpack_ok a.toModel.toBits.toBitVec with h1 | ⟨s, h1⟩ | h1
  · exact h1
  · simp [Float.isFinite, Float.Model.isFinite, Float.Model.unpack, h1, UnpackedFloat.isFinite] at h
  · simp [Float.isFinite, Float.Model.isFinite, Float.Model.unpack, h1, UnpackedFloat.isFinite] at h

theorem unpack_ofpack (u : UnpackedFloat) :
    (Float.Model.pack u).unpack = UnpackedFloat.unpack B (UnpackedFloat.pack B u) := by
  simp [Float.Model.pack, Float.Model.unpack]

theorem unpack_pack_zero (s : Sign) :
    UnpackedFloat.unpack B (UnpackedFloat.pack B (.zero s)) = .zero s := by
  cases s <;> rfl

theorem rep_zero : Rep 0 := ⟨0, 0, by decide, by decide, by decide, by simp⟩

/-- A correctly rounded unpacked result below the overflow threshold survives packing. -/
theorem lift_round {x : Rat} {u : UnpackedFloat} (hx : ab x < two 1023) (hu : UOk u)
    (hr : Rounds x (uval u)) :
    (Float.ofModel (Float.Model.pack u)).isFinite = true ∧
      Rounds x (val (Float.ofModel (Float.Model.pack u))) := by
  have key : (Float.Model.pack u).unpack = u := by
    rw [unpack_ofpack]
    match u, hu, hr with
    | .zero s, _, _ => exact unpack_pack_zero s
    | .finite s m e hm, hu, hr =>
      apply unpack_pack_canon _ hu
      apply Classical.byContradiction
      intro hc
      have hm2 : 2 ^ 52 ≤ m := by obtain ⟨_, _, _, h⟩ := hu; omega
      have a1 : two 52 ≤ (m : Rat) := by
        rw [show two 52 = ((2 ^ 52 : Nat) : Rat) from two_nat 52]; exact_mod_cast hm2
      have a2 := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (two_pos e))
      rw [← two_add] at a2
      have a3 : two 1024 ≤ two (52 + e) := two_le (by omega)
      have a4 : two 1024 = 2 * two 1023 := two_succ 1023
      have near := hr.near 0 rep_zero
      cases s <;> simp only [uval] at near <;> unfold ab at near hx <;> grind
  constructor
  · simp only [Float.isFinite, Float.Model.isFinite, key]
    match u, hu with
    | .zero _, _ => rfl
    | .finite .., _ => rfl
  · simp only [val, key]; exact hr

/-- Rounding theorem for signed magnitudes. -/
theorem round_signed (s : Sign) (M : Nat) (e : Int) (acc : Accuracy) (y : Rat) (hy0 : 0 ≤ y)
    (hy : Describes (ExtendedMantissa.ofMantissaAndAccuracy M acc) y)
    (hT : e ≤ tgt M e) (hM : 0 < M ∨ tgt M e = -1074) :
    UOk (roundWithAccuracy B s M e acc) ∧
      Rounds (match s with | .positive => y * two e | .negative => -(y * two e))
        (uval (roundWithAccuracy B s M e acc)) := by
  obtain ⟨R, h1, h2, h3, h4, h5, h6⟩ := round_core s M e acc y hy hT hM
  have hTm : -1074 ≤ tgt M e := by rw [tgt_eq]; omega
  have hr := rounds_of_core (Rat.mul_nonneg hy0 (Rat.le_of_lt (two_pos e))) h1 hTm h4 h5 h6
  refine ⟨h2, ?_⟩
  rw [h3]
  cases s
  · exact rounds_neg hr
  · exact hr

theorem natCast_nonneg (m : Nat) : (0 : Rat) ≤ m := by exact_mod_cast Nat.zero_le m

theorem rounds_self {x : Rat} (h : Rep x) : Rounds x x := by
  have h0 : ab (x - x) = 0 := by unfold ab; grind
  have p1 := two_pos (-53)
  have p2 := two_pos (-1075)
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

theorem mul_unpacked {a b : UnpackedFloat} (ha : UOk a) (hb : UOk b) :
    UOk (UnpackedFloat.mul B a b) ∧ Rounds (uval a * uval b) (uval (UnpackedFloat.mul B a b)) := by
  match a, b, ha, hb with
  | .zero _, .zero _, _, _ => exact ⟨trivial, rounds_zero (by simp [uval])⟩
  | .zero _, .finite .., _, _ => exact ⟨trivial, rounds_zero (by simp [uval])⟩
  | .finite .., .zero _, _, _ => exact ⟨trivial, rounds_zero (by simp [uval])⟩
  | .finite s₁ m₁ e₁ h₁, .finite s₂ m₂ e₂ h₂, ha, hb =>
    have hpos : 0 < m₁ * m₂ := Nat.mul_pos h₁ h₂
    have hlog : (2 ^ 52 ≤ m₁ ∨ 2 ^ 52 ≤ m₂) → 52 ≤ (m₁ * m₂).log2 := by
      intro h
      apply (Nat.le_log2 (by omega)).2
      rcases h with h | h
      · exact Nat.le_trans h (Nat.le_mul_of_pos_right _ h₂)
      · exact Nat.le_trans h (Nat.le_mul_of_pos_left _ h₁)
    have hT : e₁ + e₂ ≤ tgt (m₁ * m₂) (e₁ + e₂) := by
      rw [tgt_eq]
      obtain ⟨_, _, _, c1⟩ := ha
      obtain ⟨_, _, _, c2⟩ := hb
      rcases c1 with c1 | c1
      · have := hlog (.inl c1); omega
      · rcases c2 with c2 | c2
        · have := hlog (.inr c2); omega
        · omega
    have r := round_signed (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact ((m₁ * m₂ : Nat) : Rat)
      (natCast_nonneg _) rfl hT (.inl hpos)
    refine ⟨r.1, ?_⟩
    have e : uval (.finite s₁ m₁ e₁ h₁) * uval (.finite s₂ m₂ e₂ h₂) =
        (match s₁ * s₂ with
          | .positive => (((m₁ * m₂ : Nat) : Rat) * two (e₁ + e₂))
          | .negative => -(((m₁ * m₂ : Nat) : Rat) * two (e₁ + e₂))) := by
      rw [two_add, Rat.natCast_mul]
      cases s₁ <;> cases s₂ <;> simp only [uval] <;>
        first | (change _ = (m₁ * m₂ : Rat) * _; grind) | (change _ = -((m₁ * m₂ : Rat) * _); grind)
    rw [e]; exact r.2


theorem log2_shift {m : Nat} (h : 0 < m) (k : Nat) : (m <<< k).log2 = m.log2 + k := by
  have hp := Nat.two_pow_pos k
  have b := log2_bounds h
  rw [Nat.shiftLeft_eq]
  have hne : m * 2 ^ k ≠ 0 := by have := Nat.mul_pos h hp; omega
  apply Nat.le_antisymm
  · have : (m * 2 ^ k).log2 < m.log2 + k + 1 := by
      apply (Nat.log2_lt hne).2
      rw [show m.log2 + k + 1 = m.log2 + 1 + k by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right b.2 hp
    omega
  · apply (Nat.le_log2 hne).2
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ b.1

theorem round_ok (s : Sign) {m : Nat} (hm : 0 < m) (e : Int) :
    UOk (UnpackedFloat.round B s m e) ∧
      Rounds (match s with | .positive => (m * two e : Rat) | .negative => -(m * two e : Rat))
        (uval (UnpackedFloat.round B s m e)) := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, (e - tgt m e).toNat = k := ⟨_, rfl⟩
  have hu : UnpackedFloat.round B s m e = roundWithAccuracy B s (m <<< k) (e - k) .exact := by
    rw [← hk]; rfl
  have hv : (((m <<< k : Nat) : Rat)) * two (e - k) = m * two e := by
    rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← two_nat, Rat.mul_assoc, ← two_add]
    congr 2; omega
  have hpos : 0 < m <<< k := by
    rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hm (Nat.two_pow_pos k)
  have hT : e - k ≤ tgt (m <<< k) (e - k) := by
    rw [tgt_eq, log2_shift hm]; rw [tgt_eq] at hk; omega
  have r := round_signed s (m <<< k) (e - k) .exact ((m <<< k : Nat) : Rat)
    (natCast_nonneg _) rfl hT (.inl hpos)
  rw [hu]; simp only [hv] at r; exact r

theorem normalize_ok (S : Int) (e : Int) :
    UOk (normalize B S e .positive) ∧ Rounds (S * two e) (uval (normalize B S e .positive)) := by
  unfold normalize
  rcases Int.lt_trichotomy S 0 with h | h | h
  · have hc : compare S 0 = .lt := Int.compare_eq_lt.2 h
    rw [hc]
    have r := round_ok .negative (m := (-S).toNat) (by omega) e
    have : (S : Rat) = -(((-S).toNat : Nat) : Rat) := by
      have h2 : S = -(((-S).toNat : Nat) : Int) := by omega
      have h3 := congrArg (Int.cast (R := Rat)) h2
      rw [Rat.intCast_neg] at h3; exact h3
    rw [this, Rat.neg_mul]; exact r
  · subst h; exact ⟨trivial, rounds_zero (by simp)⟩
  · have hc : compare S 0 = .gt := Int.compare_eq_gt.2 h
    rw [hc]
    have r := round_ok .positive (m := S.toNat) (by omega) e
    have : (S : Rat) = ((S.toNat : Nat) : Rat) := by
      have h2 : S = ((S.toNat : Nat) : Int) := by omega
      exact congrArg (Int.cast (R := Rat)) h2
    rw [this]; exact r

theorem uval_apply (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    uval (.finite s m e h) = ((s.apply m : Int) : Rat) * two e := by
  cases s
  · simp only [uval, Sign.apply, Rat.intCast_neg, Rat.neg_mul]; rfl
  · rfl

theorem align (s : Sign) (m : Nat) (e f : Int) (h : f ≤ e) :
    ((s.apply ((decreaseExponent m e f).1 : Nat) : Int) : Rat) * two f = ((s.apply m : Int) : Rat) * two e := by
  obtain ⟨n, hn⟩ := Int.le.dest h
  have h1 : (decreaseExponent m e f).1 = m * 2 ^ n := by
    simp only [decreaseExponent]; rw [show (e - f).toNat = n by omega, Nat.shiftLeft_eq]
  have h2 : (s.apply ((m * 2 ^ n : Nat) : Int) : Int) = s.apply m * ((2 ^ n : Nat) : Int) := by
    cases s <;> simp only [Sign.apply] <;> rw [Int.natCast_mul]
    rw [Int.neg_mul]
  rw [h1, h2, Rat.intCast_mul, ← hn, two_add, two_nat]
  change _ * ((2 ^ n : Nat) : Rat) * _ = _
  grind

theorem add_unpacked {a b : UnpackedFloat} (ha : UOk a) (hb : UOk b) :
    UOk (UnpackedFloat.add B a b) ∧ Rounds (uval a + uval b) (uval (UnpackedFloat.add B a b)) := by
  match a, b, ha, hb with
  | .zero s, .zero t, _, _ =>
    have h : UnpackedFloat.add B (.zero s) (.zero t) = .zero (if s == t then s else .positive) := by
      cases s <;> cases t <;> rfl
    rw [h]; exact ⟨trivial, rounds_zero (by change (0 : Rat) + 0 = 0; decide +kernel)⟩
  | .zero s, .finite t m e h, _, hb =>
    refine ⟨hb, ?_⟩
    have : uval (.zero s) + uval (.finite t m e h) = uval (.finite t m e h) := by
      change 0 + _ = _; grind
    rw [this]; exact rounds_self (uok_rep hb)
  | .finite t m e h, .zero s, ha, _ =>
    refine ⟨ha, ?_⟩
    have : uval (.finite t m e h) + uval (.zero s) = uval (.finite t m e h) := by
      change _ + 0 = _; grind
    rw [this]; exact rounds_self (uok_rep ha)
  | .finite s₁ m₁ e₁ h₁, .finite s₂ m₂ e₂ h₂, _, _ =>
    have r := normalize_ok (s₁.apply (decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
      s₂.apply (decreaseExponent m₂ e₂ (min e₁ e₂)).1) (min e₁ e₂)
    rw [Rat.intCast_add, Rat.add_mul, align _ _ _ _ (by omega), align _ _ _ _ (by omega)] at r
    rw [uval_apply, uval_apply]; exact r

theorem describes_fraction (q num den : Nat) (h : num < den) :
    Describes (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction num den))
      (q + (num : Rat) / den) := by
  have hd : (0 : Rat) < den := by exact_mod_cast (by omega : 0 < den)
  generalize hf : (num : Rat) / den = f
  have hf' : (num : Rat) = f * den := by grind
  have lt1 : (num : Rat) < den := by exact_mod_cast h
  have f1 : f < 1 := by
    apply Classical.byContradiction; intro hc
    have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.1 hc) (Rat.le_of_lt hd); grind
  unfold accuracyOfFraction
  split
  · rename_i h0
    have : (num : Rat) = 0 := by rw [h0]; rfl
    have : f = 0 := by rw [← hf, this]; grind
    change _ = (q : Rat); rw [this]; grind
  · rename_i h0
    have n0 : (0 : Rat) < num := by exact_mod_cast (by omega : 0 < num)
    have f0 : 0 < f := by
      apply Classical.byContradiction; intro hc
      have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.1 hc) (Rat.le_of_lt hd); grind
    rcases Nat.lt_trichotomy (2 * num) den with hc | hc | hc
    · rw [Nat.compare_eq_lt.2 hc]
      have c : 2 * (num : Rat) < den := by exact_mod_cast hc
      have : 2 * f < 1 := by
        apply Classical.byContradiction; intro hc
        have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.1 hc) (Rat.le_of_lt hd); grind
      simp only [ExtendedMantissa.ofMantissaAndAccuracy, Describes]; grind
    · rw [Nat.compare_eq_eq.2 hc]
      have c : 2 * (num : Rat) = den := by exact_mod_cast hc
      have : 2 * f = 1 := by
        have : (2 * f - 1) * den = 0 := by grind
        rcases Rat.mul_eq_zero.1 this with h | h <;> grind
      simp only [ExtendedMantissa.ofMantissaAndAccuracy, Describes]; grind
    · rw [Nat.compare_eq_gt.2 hc]
      have c : (den : Rat) < 2 * num := by exact_mod_cast hc
      have : 1 < 2 * f := by
        apply Classical.byContradiction; intro hc
        have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.1 hc) (Rat.le_of_lt hd); grind
      simp only [ExtendedMantissa.ofMantissaAndAccuracy, Describes]; grind


theorem div_core {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (s : Sign) :
    let c := divCore B m₁ e₁ m₂ e₂
    UOk (roundWithAccuracy B s c.1 c.2.1 c.2.2) ∧
      Rounds (match s with
        | .positive => (m₁ * two e₁ / (m₂ * two e₂) : Rat)
        | .negative => -(m₁ * two e₁ / (m₂ * two e₂) : Rat))
        (uval (roundWithAccuracy B s c.1 c.2.1 c.2.2)) := by
  let Q := B.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂)
  have hQ : Q = max ((m₁.log2 : Int) + e₁ - (m₂.log2 + e₂) - 53) (-1074) := by
    simp only [Q, Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
    have : (2:Int)^(11-1) = 1024 := by decide
    simp only [this]; omega
  let E := min (e₁ - e₂) Q
  obtain ⟨k, hk⟩ : ∃ k : Nat, (e₁ - e₂ - E).toNat = k := ⟨_, rfl⟩
  have hkE : e₁ - e₂ = E + k := by omega
  have hc : divCore B m₁ e₁ m₂ e₂ =
      ((m₁ <<< k) / m₂, E, accuracyOfFraction ((m₁ <<< k) % m₂) m₂) := by
    simp only [divCore]; rw [← hk]
  intro c
  have hcc : c = ((m₁ <<< k) / m₂, E, accuracyOfFraction ((m₁ <<< k) % m₂) m₂) := hc
  rw [hcc]
  dsimp only
  generalize hN : m₁ <<< k = N
  have hNl : N.log2 = m₁.log2 + k := by rw [← hN, log2_shift h₁]
  have hNpos : 0 < N := by
    rw [← hN, Nat.shiftLeft_eq]; exact Nat.mul_pos h₁ (Nat.two_pow_pos k)
  have bN := log2_bounds hNpos
  have b2 := log2_bounds h₂
  -- quotient has at least log2 N - log2 m₂ bits
  have hq : m₂.log2 + 1 ≤ N.log2 → 0 < N / m₂ ∧ N.log2 ≤ (N / m₂).log2 + m₂.log2 + 1 := by
    intro hle
    have h1 : 2 ^ (N.log2 - m₂.log2 - 1) ≤ N / m₂ := by
      rw [Nat.le_div_iff_mul_le h₂]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt b2.2))
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) bN.1
    have h2 : 0 < N / m₂ := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h1
    exact ⟨h2, by have := (Nat.le_log2 (by omega)).2 h1; omega⟩
  have hT : E ≤ tgt (N / m₂) E := by
    rw [tgt_eq]
    by_cases hle : m₂.log2 + 1 ≤ N.log2
    · have := (hq hle).2; omega
    · omega
  have hM : 0 < N / m₂ ∨ tgt (N / m₂) E = -1074 := by
    by_cases hle : m₂.log2 + 1 ≤ N.log2
    · exact .inl (hq hle).1
    · rcases Nat.eq_zero_or_pos (N / m₂) with h0 | h0
      · right; rw [h0, tgt_eq, Nat.log2_zero]; omega
      · exact .inl h0
  have hm2 : (0 : Rat) < m₂ := by exact_mod_cast h₂
  have hy0 : (0 : Rat) ≤ ((N / m₂ : Nat) : Rat) + ((N % m₂ : Nat) : Rat) / m₂ := by
    have a := natCast_nonneg (N / m₂)
    have b := Rat.mul_nonneg (natCast_nonneg (N % m₂)) (Rat.le_of_lt (Rat.inv_pos.2 hm2))
    rw [Rat.div_def]; grind
  have r := round_signed s (N / m₂) E _ _ hy0
    (describes_fraction (N / m₂) (N % m₂) m₂ (Nat.mod_lt _ h₂)) hT hM
  have hval : (((N / m₂ : Nat) : Rat) + ((N % m₂ : Nat) : Rat) / m₂) * two E =
      m₁ * two e₁ / (m₂ * two e₂) := by
    have a : ((N : Nat) : Rat) = (m₂ : Rat) * ((N / m₂ : Nat) : Rat) + ((N % m₂ : Nat) : Rat) := by
      have := congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod N m₂).symm
      rw [Rat.natCast_add, Rat.natCast_mul] at this; exact this
    have b : ((N : Nat) : Rat) = m₁ * two k := by
      rw [← hN, Nat.shiftLeft_eq, Rat.natCast_mul, two_nat]
    have c : two e₁ = two E * two k * two e₂ := by
      rw [← two_add, ← two_add]; congr 1; omega
    have d := two_pos e₂
    have hne : (m₂ : Rat) * two e₂ ≠ 0 := by
      have := Rat.mul_pos hm2 d; grind
    have hne2 : (m₂ : Rat) ≠ 0 := by grind
    rw [c]
    have e1 : (((N / m₂ : Nat) : Rat) + ((N % m₂ : Nat) : Rat) / m₂) = (N : Rat) / m₂ := by
      rw [a]; grind
    rw [e1, b]; grind
  rw [← hval]; exact r

theorem div_finite (s₁ s₂ : Sign) {m₁ m₂ : Nat} (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    UOk (UnpackedFloat.div B (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂)) ∧
      Rounds (uval (.finite s₁ m₁ e₁ h₁) / uval (.finite s₂ m₂ e₂ h₂))
        (uval (UnpackedFloat.div B (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂))) := by
  have r := div_core (e₁ := e₁) (e₂ := e₂) h₁ h₂ (s₁ / s₂)
  have e : uval (.finite s₁ m₁ e₁ h₁) / uval (.finite s₂ m₂ e₂ h₂) =
      (match s₁ / s₂ with
        | .positive => (m₁ * two e₁ / (m₂ * two e₂) : Rat)
        | .negative => -(m₁ * two e₁ / (m₂ * two e₂) : Rat)) := by
    have p : (m₂ : Rat) * two e₂ ≠ 0 := by
      have a : (0 : Rat) < m₂ := by exact_mod_cast h₂
      have := Rat.mul_pos a (two_pos e₂); grind
    generalize hx : (m₁ : Rat) * two e₁ = x
    generalize hy : (m₂ : Rat) * two e₂ = y at p
    cases s₁ <;> cases s₂ <;> simp only [uval, hx, hy]
    · change -x / -y = x / y; grind
    · change -x / y = -(x / y); grind
    · change x / -y = -(x / y); grind
    · rfl
  rw [e]; exact r

theorem div_unpacked {a b : UnpackedFloat} (ha : UOk a) (hb : UOk b) (h0 : uval b ≠ 0) :
    UOk (UnpackedFloat.div B a b) ∧ Rounds (uval a / uval b) (uval (UnpackedFloat.div B a b)) := by
  cases b with
  | zero s => exact (h0 rfl).elim
  | infinity s => exact hb.elim
  | notANumber => exact hb.elim
  | finite s₂ m₂ e₂ h₂ =>
    cases a with
    | infinity s => exact ha.elim
    | notANumber => exact ha.elim
    | zero s =>
      have h : UnpackedFloat.div B (.zero s) (.finite s₂ m₂ e₂ h₂) = .zero (s / s₂) := rfl
      have h' : uval (.zero s) = 0 := rfl
      rw [h, h']
      exact ⟨trivial, rounds_zero (by rw [Rat.div_def]; grind)⟩
    | finite s₁ m₁ e₁ h₁ => exact div_finite s₁ s₂ e₁ e₂ h₁ h₂

theorem canon_lt {m₁ m₂ : Nat} {e₁ e₂ : Int} (c₁ : Canon m₁ e₁) (c₂ : Canon m₂ e₂)
    (h : e₁ < e₂) : (m₁ : Rat) * two e₁ < m₂ * two e₂ := by
  obtain ⟨_, h1, h2, _⟩ := c₁
  obtain ⟨_, _, _, h3⟩ := c₂
  have h3 : 2 ^ 52 ≤ m₂ := by omega
  have a : (m₁ : Rat) < two 53 := by
    rw [show two 53 = ((2 ^ 53 : Nat) : Rat) from two_nat 53]; exact_mod_cast h1
  have b : two 52 ≤ (m₂ : Rat) := by
    rw [show two 52 = ((2 ^ 52 : Nat) : Rat) from two_nat 52]; exact_mod_cast h3
  have a' := Rat.mul_lt_mul_of_pos_right a (two_pos e₁)
  have b' := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (two_pos e₂))
  rw [← two_add] at a' b'
  have := two_le (show 53 + e₁ ≤ 52 + e₂ by omega)
  grind

/-- Lexicographic comparison of canonical magnitudes is comparison of values. -/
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

/-- IEEE comparison of finite values never rounds. -/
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

/-! ## Public refinement theorems about `Float` itself -/

theorem add_rounds {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : ab (val a + val b) < two 1023) :
    (a + b).isFinite = true ∧ Rounds (val a + val b) (val (a + b)) :=
  have r := add_unpacked (fin_ok ha) (fin_ok hb)
  lift_round h r.1 r.2

theorem mul_rounds {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : ab (val a * val b) < two 1023) :
    (a * b).isFinite = true ∧ Rounds (val a * val b) (val (a * b)) :=
  have r := mul_unpacked (fin_ok ha) (fin_ok hb)
  lift_round h r.1 r.2

theorem div_rounds {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : val b ≠ 0) (h : ab (val a / val b) < two 1023) :
    (a / b).isFinite = true ∧ Rounds (val a / val b) (val (a / b)) := by
  have r := div_unpacked (fin_ok ha) (fin_ok hb) h0
  have q := lift_round (x := val a / val b) h r.1 r.2
  have e : a / b = Float.ofModel (Float.Model.pack
      (UnpackedFloat.div B a.toModel.unpack b.toModel.unpack)) := rfl
  rw [e]; exact q

theorem lt_iff (a b : Float) :
    a < b ↔ UnpackedFloat.compare a.toModel.unpack b.toModel.unpack = some .lt := by
  have h : a < b ↔ Float.lt a b = true := Iff.rfl
  have h2 : a.toModel < b.toModel ↔ Float.Model.lt a.toModel b.toModel = true := Iff.rfl
  rw [h, Float.lt, decide_eq_true_iff, h2, Float.Model.lt, UnpackedFloat.lt]
  cases UnpackedFloat.compare a.toModel.unpack b.toModel.unpack with
  | none => simp
  | some o => cases o <;> simp

theorem le_iff (a b : Float) :
    a ≤ b ↔ ∃ o, UnpackedFloat.compare a.toModel.unpack b.toModel.unpack = some o ∧ o ≠ .gt := by
  have h : a ≤ b ↔ Float.le a b = true := Iff.rfl
  have h2 : a.toModel ≤ b.toModel ↔ Float.Model.le a.toModel b.toModel = true := Iff.rfl
  rw [h, Float.le, decide_eq_true_iff, h2, Float.Model.le, UnpackedFloat.le]
  cases UnpackedFloat.compare a.toModel.unpack b.toModel.unpack with
  | none => simp
  | some o => cases o <;> simp [Ordering.isLE]

theorem lt_exact {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    a < b ↔ val a < val b := by
  obtain ⟨o, h1, h2⟩ := compare_unpacked (fin_ok ha) (fin_ok hb)
  rw [lt_iff, h1]; unfold val
  cases o <;> simp at h2 ⊢ <;> grind

theorem le_exact {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    a ≤ b ↔ val a ≤ val b := by
  obtain ⟨o, h1, h2⟩ := compare_unpacked (fin_ok ha) (fin_ok hb)
  rw [le_iff, h1]; unfold val
  cases o <;> simp at h2 ⊢ <;> grind

theorem ab_nonneg (x : Rat) : 0 ≤ ab x := by unfold ab; grind

/-- Rounding preserves strict order up to ties. It cannot reverse two values. -/
theorem rounds_mono {x y r s : Rat} (hx : Rounds x r) (hy : Rounds y s) (h : x < y) : r ≤ s := by
  have h1 := hx.near s hy.rep
  have h2 := hy.near r hx.rep
  unfold ab at h1 h2; grind


theorem rounds_exact {x r : Rat} (h : Rounds x r) (hx : Rep x) : r = x := by
  have := h.near x hx
  unfold ab at this; grind

/-! ## 2. A verified forward error analyser -/

/-- Straight-line f64 expressions. `lit f q` pairs a machine constant with its ideal value. -/
inductive Ex where
  | inp (i : Nat)
  | prod (i j : Nat)
  | lit (f : Float) (q : Rat)
  | add (a b : Ex)
  | mul (a b : Ex)
  | div (a : Ex) (f : Float) (q : Rat)
  | guard (a : Ex)

abbrev Env := Nat → Option Float

/-- Machine evaluation. Every operation is Lean's binary64 `Float` operation. -/
def Ex.run (x : Env) : Ex → Float
  | .inp i => (x i).getD 0
  | .prod i j => match x i, x j with
    | some a, some b => a * b
    | _, _ => 0
  | .lit f _ => f
  | .add a b => a.run x + b.run x
  | .mul a b => a.run x * b.run x
  | .div a f _ => a.run x / f
  | .guard a => if (a.run x).isFinite then a.run x else 0

/-- Ideal evaluation over exact rationals. -/
def Ex.ideal (q : Nat → Rat) : Ex → Rat
  | .inp i => q i
  | .prod i j => q i * q j
  | .lit _ r => r
  | .add a b => a.ideal q + b.ideal q
  | .mul a b => a.ideal q * b.ideal q
  | .div a _ r => a.ideal q / r
  | .guard a => a.ideal q

/-- An ideal magnitude bound and an absolute machine error bound. -/
structure Bd where
  mag : Rat
  err : Rat

def eps : Rat := two (-53)
def tiny : Rat := two (-1075)

def Bd.round (m d : Rat) : Bd := ⟨m, d + (m + d) * eps + tiny⟩

def mulBd (a b : Bd) : Bd := .round (a.mag * b.mag) (a.mag * b.err + b.mag * a.err + a.err * b.err)

def Ex.bd (s : Nat → Bd) : Ex → Bd
  | .inp i => s i
  | .prod i j => mulBd (s i) (s j)
  | .lit f q => ⟨ab q, ab (val f - q)⟩
  | .add a b => .round ((a.bd s).mag + (b.bd s).mag) ((a.bd s).err + (b.bd s).err)
  | .mul a b => mulBd (a.bd s) (b.bd s)
  | .div a f q => .round ((a.bd s).mag * ab (1 / q))
      ((a.bd s).mag * ab (1 / val f - 1 / q) + (a.bd s).err * ab (1 / val f))
  | .guard a => a.bd s

/-- No intermediate magnitude reaches the overflow guard and constants are usable. -/
def Ex.ok (s : Nat → Bd) : Ex → Bool
  | .inp _ => true
  | .prod i j => decide ((mulBd (s i) (s j)).mag + (mulBd (s i) (s j)).err < two 1023)
  | .lit f _ => f.isFinite
  | .add a b => a.ok s && b.ok s && decide (((Ex.add a b).bd s).mag + ((Ex.add a b).bd s).err < two 1023)
  | .mul a b => a.ok s && b.ok s && decide (((Ex.mul a b).bd s).mag + ((Ex.mul a b).bd s).err < two 1023)
  | .div a f q => a.ok s && f.isFinite && decide (val f ≠ 0) && decide (q ≠ 0) &&
      decide (((Ex.div a f q).bd s).mag + ((Ex.div a f q).bd s).err < two 1023)
  | .guard a => a.ok s

/-- `f` is finite, approximates `q` within `b.err`, and `|q| ≤ b.mag`. -/
def Approx (f : Float) (q : Rat) (b : Bd) : Prop :=
  f.isFinite = true ∧ ab (val f - q) ≤ b.err ∧ ab q ≤ b.mag

theorem ab_mul (x y : Rat) : ab (x * y) = ab x * ab y := by
  unfold ab
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have := Rat.mul_nonneg hx hy; grind
  · have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
    by_cases h : 0 ≤ x * y <;> grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
    by_cases h : 0 ≤ x * y <;> grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    by_cases h : 0 ≤ x * y <;> grind

theorem ab_mul_le {x y a b : Rat} (hx : ab x ≤ a) (hy : ab y ≤ b) : ab (x * y) ≤ a * b := by
  rw [ab_mul]
  have h1 := Rat.mul_le_mul_of_nonneg_right hx (ab_nonneg y)
  have h2 := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans (ab_nonneg x) hx)
  exact Rat.le_trans h1 h2

theorem round_step {x q r m d : Rat} (h1 : ab (x - q) ≤ d) (h2 : ab q ≤ m) (hr : Rounds x r) :
    ab (r - q) ≤ (Bd.round m d).err := by
  have e := hr.error
  have hx : ab x ≤ m + d := by unfold ab at *; grind
  have := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt (two_pos (-53)))
  change ab (r - q) ≤ d + (m + d) * two (-53) + two (-1075)
  have t : ab (r - q) ≤ ab (r - x) + ab (x - q) := by unfold ab; grind
  grind

theorem round_small {x q m d : Rat} (h1 : ab (x - q) ≤ d) (h2 : ab q ≤ m)
    (h : (Bd.round m d).mag + (Bd.round m d).err < two 1023) : ab x < two 1023 := by
  have hx : ab x ≤ m + d := by unfold ab at *; grind
  have := Rat.mul_nonneg (Rat.le_trans (ab_nonneg x) hx) (Rat.le_of_lt (two_pos (-53)))
  have p := two_pos (-1075)
  change m + (d + (m + d) * two (-53) + two (-1075)) < two 1023 at h
  grind

theorem approx_mul {f g : Float} {p q : Rat} {a b : Bd} (hf : Approx f p a) (hg : Approx g q b)
    (h : (mulBd a b).mag + (mulBd a b).err < two 1023) : Approx (f * g) (p * q) (mulBd a b) := by
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨g1, g2, g3⟩ := hg
  have hd : ab (val f * val g - p * q) ≤ a.mag * b.err + b.mag * a.err + a.err * b.err := by
    have e : val f * val g - p * q =
        p * (val g - q) + q * (val f - p) + (val f - p) * (val g - q) := by grind
    have h1 := ab_mul_le f3 g2
    have h2 := ab_mul_le g3 f2
    have h3 := ab_mul_le f2 g2
    rw [e]; unfold ab at *; grind
  have hm := ab_mul_le f3 g3
  have r := mul_rounds f1 g1 (round_small hd hm h)
  exact ⟨r.1, round_step hd hm r.2, hm⟩

theorem approx_zero {b : Bd} (h : 0 ≤ b.err) (h' : 0 ≤ b.mag) : Approx 0 0 b :=
  ⟨by decide +kernel, by rw [show ab (val 0 - 0) = 0 by decide +kernel]; exact h,
    by rw [show ab 0 = 0 by decide +kernel]; exact h'⟩

theorem bd_nonneg {f q b} (h : Approx f q b) : 0 ≤ b.err ∧ 0 ≤ b.mag :=
  ⟨Rat.le_trans (ab_nonneg _) h.2.1, Rat.le_trans (ab_nonneg _) h.2.2⟩

/-- Soundness of the analyser. A missing input is the machine and ideal value zero. -/
theorem analysis_sound (x : Env) (q : Nat → Rat) (s : Nat → Bd)
    (hin : ∀ i, Approx ((x i).getD 0) (q i) (s i)) (hnone : ∀ i, x i = none → q i = 0)
    (e : Ex) (hok : e.ok s = true) : Approx (e.run x) (e.ideal q) (e.bd s) := by
  induction e with
  | inp i => exact hin i
  | prod i j =>
    simp only [Ex.ok, decide_eq_true_eq] at hok
    have hi := hin i
    have hj := hin j
    simp only [Ex.run, Ex.ideal, Ex.bd]
    have z : 0 ≤ (mulBd (s i) (s j)).err ∧ 0 ≤ (mulBd (s i) (s j)).mag := bd_nonneg (approx_mul hi hj hok)
    cases hx : x i with
    | none => rw [hnone i hx, Rat.zero_mul]; exact approx_zero z.1 z.2
    | some a =>
      cases hy : x j with
      | none => rw [hnone j hy, Rat.mul_zero]; exact approx_zero z.1 z.2
      | some b => rw [hx] at hi; rw [hy] at hj; exact approx_mul hi hj hok
  | lit f r => exact ⟨hok, Rat.le_refl, Rat.le_refl⟩
  | add a b iha ihb =>
    simp only [Ex.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨a1, a2, a3⟩ := iha hok.1.1
    obtain ⟨b1, b2, b3⟩ := ihb hok.1.2
    have hd : ab (val (a.run x) + val (b.run x) - (a.ideal q + b.ideal q)) ≤ (a.bd s).err + (b.bd s).err := by
      unfold ab at *; grind
    have hm : ab (a.ideal q + b.ideal q) ≤ (a.bd s).mag + (b.bd s).mag := by unfold ab at *; grind
    have r := add_rounds a1 b1 (round_small hd hm hok.2)
    exact ⟨r.1, round_step hd hm r.2, hm⟩
  | mul a b iha ihb =>
    simp only [Ex.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact approx_mul (iha hok.1.1) (ihb hok.1.2) hok.2
  | div a f r iha =>
    simp only [Ex.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := hok
    obtain ⟨a1, a2, a3⟩ := iha o1
    have e1 : val (a.run x) / val f - a.ideal q / r =
        a.ideal q * (1 / val f - 1 / r) + (val (a.run x) - a.ideal q) * (1 / val f) := by
      simp only [Rat.div_def]; grind
    have hd : ab (val (a.run x) / val f - a.ideal q / r) ≤
        (a.bd s).mag * ab (1 / val f - 1 / r) + (a.bd s).err * ab (1 / val f) := by
      have h1 := ab_mul_le a3 (Rat.le_refl (a := ab (1 / val f - 1 / r)))
      have h2 := ab_mul_le a2 (Rat.le_refl (a := ab (1 / val f)))
      rw [e1]; unfold ab at h1 h2 ⊢; grind
    have hm : ab (a.ideal q / r) ≤ (a.bd s).mag * ab (1 / r) := by
      have : a.ideal q / r = a.ideal q * (1 / r) := by simp only [Rat.div_def]; grind
      rw [this]; exact ab_mul_le a3 Rat.le_refl
    have res := div_rounds a1 o2 o3 (round_small hd hm o5)
    exact ⟨res.1, round_step hd hm res.2, hm⟩
  | guard a iha =>
    have h := iha hok
    simp only [Ex.run, h.1, ite_true]; exact h

/-! ## 3. The published weighted scorer, operation by operation -/

def replyF (c : Context) : Float := if original c && c.follows && c.followsBack then 5.0 + 15.0 else 5.0

def w (i : Nat) (f : Float) (q : Rat) : Ex := .mul (.inp i) (.lit f q)

def terms (c : Context) : List Ex := [
  w 0 0.708 0.708, w 1 (replyF c) (replyWeight c), w 2 1.0 1, w 3 0.05 0.05, w 4 0.0 0,
  w 5 0.274 0.274, w 6 0.2 0.2, w 7 0.0 0, w 8 0.0 0, w 9 2.118 2.118, w 10 5.0 5,
  w 11 20.0 20, w 12 0.05 0.05, w 13 7.0 7, w 14 0.05 0.05, w 15 0.0 0,
  w 16 0.0075 0.0075, w 17 0.385 0.385,
  .mul (.mul (.prod 4 18) (.lit 0.005 0.005)) (.add (.lit 1.0 1) (.mul (.lit 0.0 0) (.inp 31))),
  .mul (.prod 4 19) (.lit 0.0 0), .mul (.prod 7 20) (.lit 0.01 0.01),
  w 21 4.0 4, w 22 (-61.8) (-61.8), w 23 (-31.2) (-31.2), w 24 (-58.8) (-58.8),
  w 25 (-234.0) (-234), w 26 (-0.02) (-0.02), w 27 0.02 0.02, w 28 25.0 25, w 29 0.0 0,
  .guard (w 30 0.000225 0.000225)]

/-- Rust's `f64` sum folds left from negative zero. -/
def total (ts : List Ex) : Ex := ts.foldl .add (.lit (-0.0) 0)

def rawF (c : Context) (x : Env) : Float := (total (terms c)).run x

def cap (i : Nat) : Rat := if (16 ≤ i && i ≤ 20) || i == 30 then 3600 else 1

def Bounded (x : Env) : Prop :=
  ∀ i f, x i = some f → f.isFinite = true ∧ ab (val f) ≤ cap i

def q (x : Env) (i : Nat) : Rat := val ((x i).getD 0)

def heads (x : Env) : Heads where
  favorite := q x 0
  reply := q x 1
  retweet := q x 2
  photo_expand := q x 3
  video_open := q x 4
  click := q x 5
  open_link := q x 6
  profile_click := q x 7
  vqv := q x 8
  share := q x 9
  share_via_dm := q x 10
  share_via_copy_link := q x 11
  dwell := q x 12
  quote := q x 13
  quoted_click := q x 14
  quoted_vqv := q x 15
  dwell_time := q x 16
  click_dwell_time := q x 17
  home_video_continuation_secs := q x 18
  user_video_continuation_secs := q x 19
  home_profile_visit_secs := q x 20
  follow_author := q x 21
  not_interested := q x 22
  block_author := q x 23
  mute_author := q x 24
  report := q x 25
  not_dwelled := q x 26
  post_unexplored := q x 27
  post_video := q x 28
  grok_analyze := q x 29
  future_time_5m_centered_secs := q x 30
  completion := q x 31

theorem ideal_total (c : Context) (x : Env) :
    (total (terms c)).ideal (q x) = raw c (heads x) := by
  simp only [total, terms, List.foldl, w, Ex.ideal, raw, interactions, attention, feedback, other, heads]
  grind

def capBd (i : Nat) : Bd := ⟨cap i, 0⟩

theorem bounded_inputs {x : Env} (h : Bounded x) (i : Nat) :
    Approx ((x i).getD 0) (q x i) (capBd i) := by
  have hc : (0:Rat) ≤ cap i := by unfold cap; split <;> decide +kernel
  cases hx : x i with
  | none => unfold q; rw [hx]; exact approx_zero (b := capBd i) Rat.le_refl hc
  | some f =>
    have := h i f hx
    refine ⟨this.1, ?_, ?_⟩
    · simp only [q, hx, Option.getD]
      have : val f - val f = 0 := by grind
      rw [this]; exact (by decide +kernel : ab 0 ≤ 0)
    · simp only [q, hx, Option.getD]; exact this.2

theorem missing_zero (x : Env) (i : Nat) (h : x i = none) : q x i = 0 := by
  simp only [q, h, Option.getD]; decide +kernel

/-- Certified absolute error of the weighted sum on `Bounded` inputs. -/
def rawErr : Rat := two (-38)

/-- The f64 weighted sum is finite and within 2⁻³⁸ of `Ranking.raw` for every bounded input. -/
theorem raw_refines (c : Context) (x : Env) (h : Bounded x) :
    Approx (rawF c x) (raw c (heads x)) ⟨2000, rawErr⟩ := by
  have hw : replyWeight c = if original c && c.follows && c.followsBack then 20 else 5 := by
    unfold replyWeight; split <;> grind
  have hok : (total (terms c)).ok capBd = true ∧
      ((total (terms c)).bd capBd).err ≤ rawErr ∧ ((total (terms c)).bd capBd).mag ≤ 2000 := by
    unfold terms replyF; rw [hw]
    cases original c && c.follows && c.followsBack
    · decide +kernel
    · decide +kernel
  have r := analysis_sound x (q x) capBd (bounded_inputs h) (missing_zero x) _ hok.1
  rw [ideal_total] at r
  exact ⟨r.1, Rat.le_trans r.2.1 hok.2.1, Rat.le_trans r.2.2 hok.2.2⟩

/-- Ideal gaps above 2⁻³⁷ keep their strict order in the machine sum. -/
theorem raw_order (c d : Context) (x y : Env) (hx : Bounded x) (hy : Bounded y)
    (gap : raw c (heads x) + 2 * rawErr < raw d (heads y)) : rawF c x < rawF d y := by
  have a := raw_refines c x hx
  have b := raw_refines d y hy
  rw [lt_exact a.1 b.1]
  have a2 := a.2.1
  have b2 := b.2.1
  unfold ab at a2 b2; grind

/-! ### Offset -/

def negSum : Float := -(-61.8 + -31.2 + -58.8 + -234.0 + -0.02)
def posSum : Float := 0.708 + 5.0 + 1.0 + 0.05 + 0.0 + 0.274 + 0.2 + 0.0 + 0.0 + 2.118 + 5.0 +
  20.0 + 0.05 + 7.0 + 0.05 + 0.0 + 4.0 + 0.02 + 25.0 + 0.0
def totSum : Float := posSum + negSum

def negE : Ex := .mul (.div (.add (.inp 0) (.lit negSum 385.82)) totSum 456.29) (.lit 0.001 0.001)
def posE : Ex := .add (.inp 0) (.lit 0.001 0.001)

def one (r : Float) : Env := fun i => if i = 0 then some r else none

/-- `offset_score` at the published weighted defaults. -/
def offsetF (r : Float) : Float :=
  if r < 0.0 then (r + negSum) / totSum * 0.001 else r + 0.001

theorem offset_constants : negSum.toBits = 0x40781D1EB851EB85 ∧ totSum.toBits = 0x407C84A3D70A3D70 := by
  decide +kernel

def baseBd (i : Nat) : Bd := if i = 0 then ⟨2000, rawErr⟩ else ⟨0, 0⟩

theorem one_inputs {r : Float} {a : Rat} (h : Approx r a ⟨2000, rawErr⟩) (i : Nat) :
    Approx ((one r i).getD 0) (if i = 0 then a else 0) (baseBd i) := by
  unfold one baseBd
  split
  · exact h
  · exact approx_zero (b := ⟨0, 0⟩) Rat.le_refl Rat.le_refl

def baseErr : Rat := two (-37)

/-- The two branches agree with the ideal branch once the raw value is off the zero seam. -/
theorem offset_refines {r : Float} {a : Rat} (h : Approx r a ⟨2000, rawErr⟩)
    (seam : a < -rawErr ∨ rawErr ≤ a) : Approx (offsetF r) (offset a) ⟨2001, baseErr⟩ := by
  have hz : (0.0 : Float).isFinite = true ∧ val 0.0 = 0 := by decide +kernel
  have h2 := h.2.1
  have hmiss : ∀ i, one r i = none → (if i = 0 then a else 0) = 0 := by
    intro i; unfold one; split <;> simp
  have p : 0 < rawErr := two_pos _
  rcases seam with hs | hs
  · have hr : r < 0.0 := by
      rw [lt_exact h.1 hz.1, hz.2]; unfold ab at h2; grind
    have hok : negE.ok baseBd = true ∧ (negE.bd baseBd).err ≤ baseErr ∧ (negE.bd baseBd).mag ≤ 2001 := by
      decide +kernel
    have s := analysis_sound (one r) _ baseBd (one_inputs h) hmiss negE hok.1
    have e1 : negE.run (one r) = offsetF r := by unfold offsetF; rw [ite_eq_left hr]; rfl
    have e2 : negE.ideal (fun i => if i = 0 then a else 0) = offset a := by
      unfold offset; rw [ite_eq_left (by grind)]; rfl
    rw [e1, e2] at s
    exact ⟨s.1, Rat.le_trans s.2.1 hok.2.1, Rat.le_trans s.2.2 hok.2.2⟩
  · have hr : ¬ r < 0.0 := by
      rw [lt_exact h.1 hz.1, hz.2]; unfold ab at h2; grind
    have hok : posE.ok baseBd = true ∧ (posE.bd baseBd).err ≤ baseErr ∧ (posE.bd baseBd).mag ≤ 2001 := by
      decide +kernel
    have s := analysis_sound (one r) _ baseBd (one_inputs h) hmiss posE hok.1
    have e1 : posE.run (one r) = offsetF r := by unfold offsetF; rw [ite_eq_right hr]; rfl
    have e2 : posE.ideal (fun i => if i = 0 then a else 0) = offset a := by
      unfold offset; rw [ite_eq_right (by grind)]; rfl
    rw [e1, e2] at s
    exact ⟨s.1, Rat.le_trans s.2.1 hok.2.1, Rat.le_trans s.2.2 hok.2.2⟩

/-! ### Author and network multipliers -/

/-- Correctly rounded `0.5.powf(k)`, built with the same rounding function as `*`.
Rust leaves `powf` precision unspecified, so equality of this function with a platform's
`powf` is an explicit assumption, tested by the script. -/
def halfPow (k : Nat) : Float :=
  .ofModel (.pack (Float.Model.UnpackedFloat.round B .positive 1 (-(k : Int))))

theorem half_two (k : Nat) : (0.5 : Rat) ^ k = two (-(k : Int)) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h := two_succ (-((k + 1 : Nat) : Int))
    rw [show -((k + 1 : Nat) : Int) + 1 = -(k : Int) by omega] at h
    rw [Rat.pow_succ, ih]; grind

/-- For every `k`, including the subnormal range and underflow to zero. -/
theorem halfPow_refines (k : Nat) :
    (halfPow k).isFinite = true ∧ Rounds ((0.5 : Rat) ^ k) (val (halfPow k)) ∧
      (k ≤ 1074 → val (halfPow k) = (0.5 : Rat) ^ k) := by
  have r := round_ok .positive (m := 1) (by decide) (-(k : Int))
  have e : ((1 : Nat) : Rat) * two (-(k : Int)) = (0.5 : Rat) ^ k := by
    rw [half_two]; change (1 : Rat) * _ = _; grind
  simp only [e] at r
  have small : ab ((0.5 : Rat) ^ k) < two 1023 := by
    rw [half_two]
    have a := two_pos (-(k : Int))
    have b : two (-(k : Int)) ≤ two 0 := two_le (by omega)
    have c : two 0 < two 1023 := by decide +kernel
    unfold ab; grind
  have l := lift_round small r.1 r.2
  refine ⟨l.1, l.2, fun hk => rounds_exact l.2 ⟨1, -(k : Int), by decide, by decide, by omega, ?_⟩⟩
  rw [half_two]; change _ = (1 : Rat) * _; grind

def diversityF (k : Nat) : Float := (1.0 - 0.25) * halfPow k + 0.25

def divErr : Rat := two (-51)

/-- Holds for every same-author index, with no pool-size assumption. -/
theorem diversity_refines (k : Nat) : Approx (diversityF k) (diversity k) ⟨1, divErr⟩ := by
  have h := halfPow_refines k
  have p := two_pos (-(k : Int))
  have p1 : two (-(k : Int)) ≤ 1 := by
    have b : two (-(k : Int)) ≤ two 0 := two_le (by omega)
    rwa [show two 0 = 1 by decide +kernel] at b
  have hb : ∀ i, Approx ((one (halfPow k) i).getD 0) (if i = 0 then (0.5 : Rat) ^ k else 0)
      (if i = 0 then ⟨1, two (-53) + two (-1075)⟩ else ⟨0, 0⟩) := by
    intro i; unfold one; split
    · refine ⟨h.1, ?_, ?_⟩
      · have e := h.2.1.error
        rw [half_two] at e ⊢
        have a : ab (two (-(k : Int))) = two (-(k : Int)) := by unfold ab; grind
        have m := Rat.mul_le_mul_of_nonneg_right p1 (Rat.le_of_lt (two_pos (-53)))
        rw [a] at e; exact Rat.le_trans e (by grind)
      · rw [half_two]; change ab _ ≤ 1; unfold ab; grind
    · exact approx_zero (b := ⟨0, 0⟩) Rat.le_refl Rat.le_refl
  let e : Ex := .add (.mul (.lit (1.0 - 0.25) (1 - 0.25)) (.inp 0)) (.lit 0.25 0.25)
  have hok : e.ok (fun i => if i = 0 then ⟨1, two (-53) + two (-1075)⟩ else ⟨0, 0⟩) = true ∧
      (e.bd (fun i => if i = 0 then ⟨1, two (-53) + two (-1075)⟩ else ⟨0, 0⟩)).err ≤ divErr ∧
      (e.bd (fun i => if i = 0 then ⟨1, two (-53) + two (-1075)⟩ else ⟨0, 0⟩)).mag ≤ 1 := by
    decide +kernel
  have s := analysis_sound _ _ _ hb (by intro i; unfold one; split <;> simp) e hok.1
  exact ⟨s.1, Rat.le_trans s.2.1 hok.2.1, Rat.le_trans s.2.2 hok.2.2⟩

def networkF (c : Context) : Float := if !c.follows || c.reply || c.repost then 0.75 else 1.0

def adjE (n : Float) (m : Rat) : Ex := .mul (.mul (.inp 0) (.inp 1)) (.lit n m)

/-- `PostFusionMultiplier::apply` after `offset_score`, without a cached score, lift or bonus. -/
def scoreF (c : Context) (k : Nat) (x : Env) : Float :=
  offsetF (rawF c x) * diversityF k * networkF c

def adjBd (i : Nat) : Bd := if i = 0 then ⟨2001, baseErr⟩ else if i = 1 then ⟨1, divErr⟩ else ⟨0, 0⟩

def scoreErr : Rat := two (-36)

theorem adjusted_refines {b : Float} {a : Rat} (h : Approx b a ⟨2001, baseErr⟩) (c : Context) (k : Nat)
    : Approx (b * diversityF k * networkF c) (adjusted c a k) ⟨2001, scoreErr⟩ := by
  let x : Env := fun i => if i = 0 then some b else if i = 1 then some (diversityF k) else none
  let y : Nat → Rat := fun i => if i = 0 then a else if i = 1 then diversity k else 0
  have hi : ∀ i, Approx ((x i).getD 0) (y i) (adjBd i) := by
    intro i; simp only [x, y, adjBd]
    split
    · exact h
    · split
      · exact diversity_refines k
      · exact approx_zero (b := ⟨0, 0⟩) Rat.le_refl Rat.le_refl
  have hn : ∀ i, x i = none → y i = 0 := by
    intro i; simp only [x, y]; split
    · simp
    · split <;> simp
  have fin : ∀ n m, (adjE n m).ok adjBd = true ∧ ((adjE n m).bd adjBd).err ≤ scoreErr ∧
      ((adjE n m).bd adjBd).mag ≤ 2001 →
      Approx (b * diversityF k * n) (a * diversity k * m) ⟨2001, scoreErr⟩ := by
    intro n m hok
    have s := analysis_sound x y adjBd hi hn (adjE n m) hok.1
    exact ⟨s.1, Rat.le_trans s.2.1 hok.2.1, Rat.le_trans s.2.2 hok.2.2⟩
  unfold adjusted networkF network
  split
  · exact fin 0.75 0.75 (by decide +kernel)
  · exact fin 1.0 1 (by decide +kernel)

/-- End-to-end error of the ordinary fresh weighted score, off the zero seam. -/
theorem score_refines (c : Context) (k : Nat) (x : Env) (h : Bounded x)
    (seam : raw c (heads x) < -rawErr ∨ rawErr ≤ raw c (heads x)) :
    Approx (scoreF c k x) (adjusted c (base c (heads x) none) k) ⟨2001, scoreErr⟩ :=
  adjusted_refines (offset_refines (raw_refines c x h) seam) c k

/-! ## 4. When the machine order is the ideal order -/

/-- Final ordering guarantee. The author index is an input: `machine_order` derives it from the first sort. -/
theorem score_order (c d : Context) (j k : Nat) (x y : Env) (hx : Bounded x) (hy : Bounded y)
    (sx : raw c (heads x) < -rawErr ∨ rawErr ≤ raw c (heads x))
    (sy : raw d (heads y) < -rawErr ∨ rawErr ≤ raw d (heads y))
    (gap : adjusted c (base c (heads x) none) j + 2 * scoreErr < adjusted d (base d (heads y) none) k) :
    scoreF c j x < scoreF d k y := by
  have a := score_refines c j x hx sx
  have b := score_refines d k y hy sy
  rw [lt_exact a.1 b.1]
  have a2 := a.2.1
  have b2 := b.2.1
  unfold ab at a2 b2; grind

/-! ### Weak monotonicity for all finite inputs, without an error margin -/

theorem rounds_double {x r : Rat} (h : Rounds x r) : ab r ≤ 2 * ab x := by
  have := h.near 0 rep_zero
  unfold ab at *; grind

/-- Two finite floats with the same nonzero value have the same decoded representation. -/
theorem unpack_unique {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : val a = val b) (h0 : val a ≠ 0) : a.toModel.unpack = b.toModel.unpack := by
  have ka := fin_ok ha
  have kb := fin_ok hb
  unfold val at h h0
  generalize a.toModel.unpack = u at *
  generalize b.toModel.unpack = v at *
  have same {m₁ m₂ : Nat} {e₁ e₂ : Int} (c₁ : Canon m₁ e₁) (c₂ : Canon m₂ e₂)
      (e : (m₁ : Rat) * two e₁ = m₂ * two e₂) : m₁ = m₂ ∧ e₁ = e₂ := by
    rcases Int.lt_trichotomy e₁ e₂ with h | h | h
    · have := canon_lt c₁ c₂ h; grind
    · subst h
      refine ⟨?_, rfl⟩
      have p := two_pos e₁
      have : (m₁ : Rat) = m₂ := by
        have : ((m₁ : Rat) - m₂) * two e₁ = 0 := by grind
        rcases Rat.mul_eq_zero.1 this with h | h <;> grind
      exact_mod_cast this
    · have := canon_lt c₂ c₁ h; grind
  match u, v, ka, kb with
  | .zero _, _, _, _ => exact absurd rfl h0
  | .finite s _ _ _, .zero _, _, _ => rw [h] at h0; exact absurd rfl h0
  | .finite s₁ m₁ e₁ h₁, .finite s₂ m₂ e₂ h₂, ka, kb =>
    have p1 := canon_pos ka
    have p2 := canon_pos kb
    cases s₁ <;> cases s₂ <;> simp only [uval] at h
    · obtain ⟨rfl, rfl⟩ := same ka kb (by grind); rfl
    · grind
    · grind
    · obtain ⟨rfl, rfl⟩ := same ka kb h; rfl

theorem val_rep {a : Float} (h : a.isFinite = true) : Rep (val a) := uok_rep (fin_ok h)

/-- `x ↦ x + n` never reverses two finite values. -/
theorem add_mono {a b n : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hn : n.isFinite = true) (sa : ab (val a + val n) < two 1023) (sb : ab (val b + val n) < two 1023)
    (h : val a ≤ val b) : val (a + n) ≤ val (b + n) := by
  have ra := (add_rounds ha hn sa).2
  have rb := (add_rounds hb hn sb).2
  by_cases e : val a = val b
  · by_cases z : val a = 0
    · have h1 : val a + val n = val n := by grind
      have h2 : val b + val n = val n := by grind
      rw [h1] at ra; rw [h2] at rb
      rw [rounds_exact ra (val_rep hn), rounds_exact rb (val_rep hn)]; exact Rat.le_refl
    · have u := unpack_unique ha hb e z
      have : a + n = b + n := by
        change Float.ofModel (.pack (UnpackedFloat.add B a.toModel.unpack n.toModel.unpack)) =
          Float.ofModel (.pack (UnpackedFloat.add B b.toModel.unpack n.toModel.unpack))
        rw [u]
      rw [this]; exact Rat.le_refl
  · exact rounds_mono ra rb (by grind)

/-- Multiplication by a positive constant never reverses two finite values. -/
theorem mul_mono {a b n : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hn : n.isFinite = true) (pn : 0 < val n)
    (sa : ab (val a * val n) < two 1023) (sb : ab (val b * val n) < two 1023)
    (h : val a ≤ val b) : val (a * n) ≤ val (b * n) := by
  have ra := (mul_rounds ha hn sa).2
  have rb := (mul_rounds hb hn sb).2
  by_cases e : val a = val b
  · by_cases z : val a = 0
    · have h1 : val a * val n = 0 := by grind
      have h2 : val b * val n = 0 := by grind
      rw [h1] at ra; rw [h2] at rb
      rw [rounds_exact ra rep_zero, rounds_exact rb rep_zero]; exact Rat.le_refl
    · have u := unpack_unique ha hb e z
      have : a * n = b * n := by
        change Float.ofModel (.pack (UnpackedFloat.mul B a.toModel.unpack n.toModel.unpack)) =
          Float.ofModel (.pack (UnpackedFloat.mul B b.toModel.unpack n.toModel.unpack))
        rw [u]
      rw [this]; exact Rat.le_refl
  · exact rounds_mono ra rb (Rat.mul_lt_mul_of_pos_right (by grind) pn)

theorem div_mono {a b n : Float} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hn : n.isFinite = true) (pn : 0 < val n)
    (sa : ab (val a / val n) < two 1023) (sb : ab (val b / val n) < two 1023)
    (h : val a ≤ val b) : val (a / n) ≤ val (b / n) := by
  have n0 : val n ≠ 0 := by grind
  have ra := (div_rounds ha hn n0 sa).2
  have rb := (div_rounds hb hn n0 sb).2
  have pi : 0 < (val n)⁻¹ := Rat.inv_pos.2 pn
  by_cases e : val a = val b
  · by_cases z : val a = 0
    · have h1 : val a / val n = 0 := by rw [z, Rat.div_def]; grind
      have h2 : val b / val n = 0 := by rw [← e, z, Rat.div_def]; grind
      rw [h1] at ra; rw [h2] at rb
      rw [rounds_exact ra rep_zero, rounds_exact rb rep_zero]; exact Rat.le_refl
    · have u := unpack_unique ha hb e z
      have : a / n = b / n := by
        have p (x : Float) : x / n =
          Float.ofModel (.pack (UnpackedFloat.div B x.toModel.unpack n.toModel.unpack)) := rfl
        rw [p a, p b, u]
      rw [this]; exact Rat.le_refl
  · refine rounds_mono ra rb ?_
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_lt_mul_of_pos_right (by grind) pi

theorem two_big {x : Rat} (h : x ≤ 4 * two 1000 + 2000) : x < two 1023 := by
  have a : 4 * two 1000 + 2000 < two 1023 := by decide +kernel
  grind

/-- `offset_score` never reverses two finite inputs of magnitude at most 2¹⁰⁰⁰.
It can only merge them. -/
theorem offset_mono {r s : Float} (hr : r.isFinite = true) (hs : s.isFinite = true)
    (br : ab (val r) ≤ two 1000) (bs : ab (val s) ≤ two 1000) (h : val r ≤ val s) :
    val (offsetF r) ≤ val (offsetF s) := by
  have hz : (0.0 : Float).isFinite = true ∧ val 0.0 = 0 := by decide +kernel
  have hn : negSum.isFinite = true ∧ ab (val negSum) ≤ 400 := by decide +kernel
  have ht : totSum.isFinite = true ∧ 0 < val totSum ∧ ab (1 / val totSum) ≤ 1 := by decide +kernel
  have hm : (0.001 : Float).isFinite = true ∧ 0 < val 0.001 ∧ ab (val 0.001) ≤ 1 := by decide +kernel
  have p : 1 ≤ two 1000 := by decide +kernel
  -- facts about the negative branch at any bounded input
  have neg {x : Float} (hx : x.isFinite = true) (bx : ab (val x) ≤ two 1000) :
      (x + negSum).isFinite = true ∧ ab (val x + val negSum) < two 1023 ∧
      ((x + negSum) / totSum).isFinite = true ∧ ab (val (x + negSum) / val totSum) < two 1023 ∧
      ab (val ((x + negSum) / totSum) * val 0.001) < two 1023 := by
    have s1 : ab (val x + val negSum) ≤ two 1000 + 400 := by
      have := hn.2; unfold ab at *; grind
    have s1' : ab (val x + val negSum) < two 1023 := two_big (by grind)
    have r1 := add_rounds hx hn.1 s1'
    have d1 := rounds_double r1.2
    have s2 : ab (val (x + negSum) / val totSum) ≤ 2 * (two 1000 + 400) := by
      have e : val (x + negSum) / val totSum = val (x + negSum) * (1 / val totSum) := by
        simp only [Rat.div_def]; grind
      rw [e]
      have := ab_mul_le (Rat.le_refl (a := ab (val (x + negSum)))) ht.2.2
      grind
    have s2' : ab (val (x + negSum) / val totSum) < two 1023 := two_big (by grind)
    have r2 := div_rounds r1.1 ht.1 (by have := ht.2.1; grind) s2'
    have d2 := rounds_double r2.2
    refine ⟨r1.1, s1', r2.1, s2', two_big ?_⟩
    have := ab_mul_le (Rat.le_refl (a := ab (val ((x + negSum) / totSum)))) hm.2.2
    grind
  have negmono {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
      (bx : ab (val x) ≤ two 1000) (b_y : ab (val y) ≤ two 1000) (hxy : val x ≤ val y) :
      val ((x + negSum) / totSum * 0.001) ≤ val ((y + negSum) / totSum * 0.001) := by
    obtain ⟨x1, x2, x3, x4, x5⟩ := neg hx bx
    obtain ⟨y1, y2, y3, y4, y5⟩ := neg hy b_y
    exact mul_mono x3 y3 hm.1 hm.2.1 x5 y5
      (div_mono x1 y1 ht.1 ht.2.1 x4 y4 (add_mono hx hy hn.1 x2 y2 hxy))
  have pos {x : Float} (bx : ab (val x) ≤ two 1000) : ab (val x + val 0.001) < two 1023 := by
    apply two_big; have := hm.2.2; unfold ab at *; grind
  have b0 : ab (val 0.0) ≤ two 1000 := by decide +kernel
  unfold offsetF
  by_cases c1 : r < 0.0
  · rw [ite_eq_left c1]
    by_cases c2 : s < 0.0
    · rw [ite_eq_left c2]; exact negmono hr hs br bs h
    · rw [ite_eq_right c2]
      rw [lt_exact hr hz.1, hz.2] at c1
      rw [lt_exact hs hz.1, hz.2] at c2
      have a := negmono hr hz.1 br b0 (by rw [hz.2]; grind)
      have b : val ((0.0 + negSum) / totSum * 0.001) ≤ val (0.0 + 0.001) := by decide +kernel
      have c := add_mono hz.1 hs hm.1 (pos b0) (pos bs) (by rw [hz.2]; grind)
      exact Rat.le_trans a (Rat.le_trans b c)
  · rw [ite_eq_right c1]
    have c2 : ¬ s < 0.0 := by
      rw [lt_exact hr hz.1, hz.2] at c1
      rw [lt_exact hs hz.1, hz.2]; grind
    rw [ite_eq_right c2]
    exact add_mono hr hs hm.1 (pos br) (pos bs) h

/-- With an ideal raw gap above 2⁻³⁷, the f64 base score cannot be ranked the wrong way,
including across the zero seam. No seam hypothesis is needed. -/
theorem base_never_inverts (c d : Context) (x y : Env) (hx : Bounded x) (hy : Bounded y)
    (gap : raw c (heads x) + 2 * rawErr < raw d (heads y)) :
    val (offsetF (rawF c x)) ≤ val (offsetF (rawF d y)) := by
  have a := raw_refines c x hx
  have b := raw_refines d y hy
  have o := raw_order c d x y hx hy gap
  rw [lt_exact a.1 b.1] at o
  have big : (2001 : Rat) ≤ two 1000 := by decide +kernel
  have e1 : rawErr ≤ 1 := by decide +kernel
  have m (f : Float) (z : Rat) (h : Approx f z ⟨2000, rawErr⟩) : ab (val f) ≤ two 1000 := by
    have h1 := h.2.1
    have h2 := h.2.2
    simp only at h1 h2
    unfold ab at *; grind
  exact offset_mono a.1 b.1 (m _ _ a) (m _ _ b) (by grind)

/-! ## 5. Exact boundaries: what the ideal model gets wrong about the machine -/

def env (xs : List (Nat × Float)) : Env := fun i => (xs.find? (·.1 == i)).map (·.2)

theorem env_bounded {xs : List (Nat × Float)}
    (h : xs.all (fun p => p.2.isFinite && decide (ab (val p.2) ≤ cap p.1)) = true) : Bounded (env xs) := by
  intro i f hf
  unfold env at hf
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
  have h1 := List.mem_of_find?_eq_some hp
  have h2 := List.find?_some hp
  have h3 := List.all_eq_true.1 h p h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2 h3
  rw [← h2]; exact h3

def lowX : Env := env [(0, 0.49), (5, 0.51), (6, 0.17)]
def highX : Env := env [(0, 0.62), (5, 0.05), (6, 0.34)]

/-- Ideal order `lowX < highX`, machine order reversed, all the way to the final score. -/
theorem inversion :
    Bounded lowX ∧ Bounded highX ∧
    raw {} (heads lowX) < raw {} (heads highX) ∧ rawF {} highX < rawF {} lowX ∧
    scoreF {} 0 highX < scoreF {} 0 lowX :=
  ⟨env_bounded (by decide +kernel), env_bounded (by decide +kernel), by decide +kernel⟩

def seamX : Env := env [(0, 0.03), (22, 0.0003436893203883495)]
def rivalX : Env := env [(0, 0.0004)]
def outside : Context := {follows := false}

/-- Rounding moves a negative ideal sum onto zero. The offset jump then turns an error below
10⁻¹⁷ into a reversed final comparison whose ideal margin exceeds 10⁻⁴. -/
theorem seam_flip :
    Bounded seamX ∧ Bounded rivalX ∧
    -(1 / 10 ^ 17) < raw {} (heads seamX) ∧ raw {} (heads seamX) < 0 ∧ val (rawF {} seamX) = 0 ∧
    adjusted {} (base {} (heads seamX) none) 0 + 1 / 10 ^ 4 <
      adjusted outside (base outside (heads rivalX) none) 0 ∧
    scoreF outside 0 rivalX < scoreF {} 0 seamX :=
  ⟨env_bounded (by decide +kernel), env_bounded (by decide +kernel), by decide +kernel⟩

/-! ### Not-a-number and infinities -/

theorem nan_unpack {a : Float} (h : a.isNaN = true) : a.toModel.unpack = .notANumber := by
  unfold Float.isNaN Float.Model.isNaN at h
  revert h
  cases a.toModel.unpack <;> simp [UnpackedFloat.isNaN]

theorem pack_nan : (Float.ofModel (Float.Model.pack .notANumber)).isNaN = true := by decide +kernel

theorem nan_add {a b : Float} (h : a.isNaN = true ∨ b.isNaN = true) : (a + b).isNaN = true := by
  have e : a + b = Float.ofModel (.pack (UnpackedFloat.add B a.toModel.unpack b.toModel.unpack)) := rfl
  rw [e]
  rcases h with h | h
  · rw [nan_unpack h]; exact pack_nan
  · rw [nan_unpack h]
    have : UnpackedFloat.add B a.toModel.unpack .notANumber = .notANumber := by
      cases a.toModel.unpack <;> rfl
    rw [this]; exact pack_nan

theorem nan_mul {a b : Float} (h : a.isNaN = true) : (a * b).isNaN = true := by
  have e : a * b = Float.ofModel (.pack (UnpackedFloat.mul B a.toModel.unpack b.toModel.unpack)) := rfl
  rw [e, nan_unpack h]; exact pack_nan

/-- Every comparison with NaN is false, on either side. -/
theorem nan_unordered {a b : Float} (h : a.isNaN = true ∨ b.isNaN = true) : ¬ a < b ∧ ¬ a ≤ b := by
  rw [lt_iff, le_iff]
  have : UnpackedFloat.compare a.toModel.unpack b.toModel.unpack = none := by
    rcases h with h | h
    · rw [nan_unpack h]; rfl
    · rw [nan_unpack h]; cases a.toModel.unpack <;> rfl
  rw [this]; simp

theorem run_foldl (x : Env) (ts : List Ex) (a : Ex) :
    (ts.foldl .add a).run x = ts.foldl (fun s t => s + t.run x) (a.run x) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => exact ih _

/-- One NaN term makes the whole weighted sum NaN. -/
theorem nan_poisons (x : Env) (ts : List Ex) (h : ∃ t ∈ ts, (t.run x).isNaN = true) :
    ((total ts).run x).isNaN = true := by
  have keep : ∀ (ts : List Ex) (s : Float), s.isNaN = true →
      (ts.foldl (fun s t => s + t.run x) s).isNaN = true := by
    intro ts; induction ts with
    | nil => exact fun _ h => h
    | cons t ts ih => exact fun s h => ih _ (nan_add (.inl h))
  have go : ∀ (ts : List Ex) (s : Float), (∃ t ∈ ts, (t.run x).isNaN = true) →
      (ts.foldl (fun s t => s + t.run x) s).isNaN = true := by
    intro ts; induction ts with
    | nil => rintro _ ⟨_, h, _⟩; simp at h
    | cons t ts ih =>
      rintro s ⟨u, hu, hn⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact keep ts _ (nan_add (.inr hn))
      · exact ih _ ⟨u, hu, hn⟩
  unfold total; rw [run_foldl]; exact go ts _ h

/-- A zero coefficient does not neutralise an infinite prediction: `inf * 0.0` is NaN. -/
theorem infinite_open_poisons (c : Context) (x : Env) (h : x 4 = some Float.inf) :
    (rawF c x).isNaN = true := by
  apply nan_poisons x (terms c)
  refine ⟨w 4 0.0 0, by simp [terms], ?_⟩
  simp only [w, Ex.run, h, Option.getD]; decide +kernel

/-- NaN survives the offset and both multipliers. -/
theorem nan_score (c : Context) (k : Nat) (x : Env) (h : (rawF c x).isNaN = true) :
    (scoreF c k x).isNaN = true := by
  unfold scoreF offsetF
  rw [ite_eq_right (nan_unordered (.inl h)).1]
  exact nan_mul (nan_mul (nan_add (.inl h)))

/-- The one guarded term: a NaN or infinite future-time contribution becomes zero. -/
theorem guard_finite (x : Env) (e : Ex) : ((Ex.guard e).run x).isFinite = true := by
  simp only [Ex.run]; split
  · assumption
  · decide +kernel

/-- Finite predictions can still overflow, and opposite overflows give NaN. -/
theorem finite_overflow :
    let big : Float := 1e308
    big.isFinite = true ∧ (rawF {} (env [(11, big)])).isInf = true ∧
      (rawF {} (env [(11, big), (25, big)])).isNaN = true := by decide +kernel

/-- `b.partial_cmp(a).unwrap_or(Equal)`, the descending comparator in the sorts. -/
def cmpDesc (a b : Float) : Ordering := if b < a then .lt else if a < b then .gt else .eq

theorem nan_ties_everything (a b : Float) (h : a.isNaN = true ∨ b.isNaN = true) :
    cmpDesc a b = .eq := by
  unfold cmpDesc
  rw [ite_eq_right (nan_unordered h.symm).1, ite_eq_right (nan_unordered h).1]

/-- Equality through NaN is not transitive, so this comparator is not a total order.
Rust then promises no particular `sort_by` result and permits a panic. -/
theorem comparator_not_transitive :
    cmpDesc 2.0 .nan = .eq ∧ cmpDesc .nan 1.0 = .eq ∧ cmpDesc 2.0 1.0 = .lt := by decide +kernel

/-- On finite values the comparator is exactly the order of the represented rationals. -/
theorem cmpDesc_exact {a b : Float} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (cmpDesc a b = .lt ↔ val b < val a) ∧ (cmpDesc a b = .eq ↔ val a = val b) ∧
      (cmpDesc a b = .gt ↔ val a < val b) := by
  unfold cmpDesc
  simp only [lt_exact ha hb, lt_exact hb ha]
  by_cases h1 : val b < val a <;> by_cases h2 : val a < val b <;> simp [h1, h2] <;> grind

/-- Best score kept by the conversation filter: replace only on `score > best`. -/
def keepBest (first : Float) (rest : List Float) : Float :=
  rest.foldl (fun best s => if best < s then s else best) first

/-- A NaN incumbent is never replaced, however good later scores are. -/
theorem nan_incumbent (n : Float) (h : n.isNaN = true) (rest : List Float) : keepBest n rest = n := by
  unfold keepBest
  induction rest with
  | nil => rfl
  | cons s ss ih => simp only [List.foldl]; rw [ite_eq_right (nan_unordered (.inl h)).1]; exact ih

/-- `f64::total_cmp` key on raw bits. Raw bits are needed because Lean's `Float` identifies
all NaNs, while `total_cmp` places negative and positive NaNs at opposite ends. -/
def totalKey (b : UInt64) : Int :=
  if b.toNat < 2 ^ 63 then b.toNat else -((b.toNat - 2 ^ 63 : Nat) : Int) - 1

theorem total_cmp_boundaries :
    let negNaN := 0xFFF8000000000000
    let posNaN := 0x7FF8000000000000
    totalKey negNaN < totalKey (-Float.inf).toBits ∧ totalKey Float.inf.toBits < totalKey posNaN ∧
    totalKey (-0.0 : Float).toBits < totalKey (0.0 : Float).toBits ∧
    cmpDesc (-0.0) 0.0 = .eq := by decide +kernel

/-- A positive NaN sorts first under `total_cmp`, but `f64::max` ignores it, so using it as the
cold-start target leaves the candidate unlifted. -/
theorem nan_target_no_lift : (0.25 : Float).maximumNumber .nan = 0.25 ∧
    (0.25 : Float).maximumNumber 0.75 = 0.75 := by decide +kernel

/-! ### Underflow and absorption: distinct ideal values, equal machine values -/

/-- The smallest positive f64 times 0.274 rounds to zero. -/
theorem underflow : let x := env [(5, Float.ofBits 1)]
    0 < raw {} (heads x) ∧ val (rawF {} x) = 0 := by decide +kernel

/-- For every finite raw value in `[0, 2⁻⁶⁴]`, the offset returns the same number, 0.001. The
ideal offset is strictly increasing there (`Ranking.offset_order`). -/
theorem offset_plateau {r : Float} (h : r.isFinite = true) (h0 : 0 ≤ val r) (h1 : val r ≤ two (-64)) :
    val (offsetF r) = val 0.001 := by
  have a : (0.0 : Float).isFinite = true ∧ val 0.0 = 0 ∧ ab (val 0.0) ≤ two 1000 ∧
      val (offsetF 0.0) = val 0.001 := by decide +kernel
  have b : (Float.ofBits 0x3BF0000000000000).isFinite = true ∧
      val (Float.ofBits 0x3BF0000000000000) = two (-64) ∧
      ab (val (Float.ofBits 0x3BF0000000000000)) ≤ two 1000 ∧
      val (offsetF (Float.ofBits 0x3BF0000000000000)) = val 0.001 ∧ two (-64) ≤ two 1000 := by
    decide +kernel
  have br : ab (val r) ≤ two 1000 := by unfold ab; grind
  have l := offset_mono a.1 h a.2.2.1 br (by rw [a.2.1]; exact h0)
  have u := offset_mono h b.1 br b.2.2.1 (by rw [b.2.1]; exact h1)
  rw [a.2.2.2] at l; rw [b.2.2.2.1] at u
  exact Rat.le_antisymm u l

/-- `Ranking.decay` is strict for every index. In f64 it is strict through index 55 only. -/
theorem decay_strict_prefix : ∀ k < 55, diversityF (k + 1) < diversityF k := by decide +kernel

theorem decay_plateau (k : Nat) (hk : 55 ≤ k) : val (diversityF k) = 0.25 := by
  obtain ⟨h1, h2, _⟩ := halfPow_refines k
  have p := two_pos (-(k : Int))
  have le55 : two (-(k : Int)) ≤ two (-55) := two_le (by omega)
  have rep55 : Rep (two (-55)) := ⟨1, -55, by decide, by decide, by decide, by change _ = (1 : Rat) * _; grind⟩
  rw [half_two] at h2
  have v0 : 0 ≤ val (halfPow k) := rounds_mono (rounds_self rep_zero) h2 p
  have v1 : val (halfPow k) ≤ two (-55) := by
    by_cases e : two (-(k : Int)) = two (-55)
    · rw [e] at h2; rw [rounds_exact h2 rep55]; exact Rat.le_refl
    · exact rounds_mono h2 (rounds_self rep55) (by grind)
  have c : (1.0 - 0.25 : Float).isFinite = true ∧ val (1.0 - 0.25) = 0.75 ∧ (0.25 : Float).isFinite = true ∧
      val 0.25 = 0.25 ∧ two (-55) < 1 ∧ (1 : Rat) < two 1023 - 1 := by decide +kernel
  have p55 := two_pos (-55)
  have m := mul_rounds c.1 h1 (by rw [c.2.1]; unfold ab; grind)
  rw [c.2.1] at m
  have m0 : 0 ≤ val ((1.0 - 0.25) * halfPow k) := by
    by_cases e : val (halfPow k) = 0
    · have := m.2; rw [e, Rat.mul_zero] at this; rw [rounds_exact this rep_zero]; exact Rat.le_refl
    · exact rounds_mono (rounds_self rep_zero) m.2 (by grind)
  have m1 : val ((1.0 - 0.25) * halfPow k) ≤ two (-55) :=
    rounds_mono m.2 (rounds_self rep55) (by grind)
  let top : Float := Float.ofBits 0x3C80000000000000
  have t : top.isFinite = true ∧ val top = two (-55) ∧ val (top + 0.25) = 0.25 ∧
      val ((0.0 : Float) + 0.25) = 0.25 ∧ (0.0 : Float).isFinite = true ∧ val 0.0 = 0 := by decide +kernel
  have s {z : Rat} (z0 : 0 ≤ z) (z1 : z ≤ two (-55)) : ab (z + val 0.25) < two 1023 := by
    rw [c.2.2.2.1]; unfold ab; grind
  have l := add_mono t.2.2.2.2.1 m.1 c.2.2.1 (s (by rw [t.2.2.2.2.2]; exact Rat.le_refl) (by rw [t.2.2.2.2.2]; grind))
    (s m0 m1) (by rw [t.2.2.2.2.2]; exact m0)
  have u := add_mono m.1 t.1 c.2.2.1 (s m0 m1) (s (by rw [t.2.1]; grind) (by rw [t.2.1]; exact Rat.le_refl))
    (by rw [t.2.1]; exact m1)
  rw [t.2.2.2.1] at l; rw [t.2.2.1] at u
  exact Rat.le_antisymm u l

/-! ### Narrowing to f32 at the feed boundary -/

/-- `as f32`: nearest-even rounding of the represented value to binary32. -/
def toF32 (a : Float) : Float32 :=
  .ofModel (.pack (match a.toModel.unpack with
    | .finite s m e _ => roundWithAccuracy Format.binary32 s m e .exact
    | u => u))

/-- Strictly ordered f64 scores can become equal in `ScoredPost.score`. -/
theorem f32_tie : let a := scoreF {} 0 (env [(0, 0.5)])
    let b := scoreF {} 0 (env [(0, 0.500000001)])
    a < b ∧ (toF32 a).toBits = (toF32 b).toBits := by decide +kernel

/-! ### Floor in ad thinning -/

/-- `(planned as f64 * (pct as f64 / 100.0)).floor() as usize` for nonnegative finite values. -/
def keptFloor (planned pct : Nat) : Nat :=
  ((UInt64.ofNat planned).toFloat * ((UInt64.ofNat pct).toFloat / 100.0)).toUInt64.toNat

theorem ofNat_exact {n : Nat} (h : n < 2 ^ 53) :
    (UInt64.ofNat n).toFloat.isFinite = true ∧ val (UInt64.ofNat n).toFloat = n := by
  have hn : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have e : (UInt64.ofNat n).toFloat =
      Float.ofModel (.pack (normalize B ((UInt64.ofNat n).toNat : Int) 0 .positive)) := rfl
  rw [e, hn]
  have r := normalize_ok (n : Int) 0
  have v : ((n : Int) : Rat) * two 0 = n := by
    rw [show two 0 = 1 by decide +kernel]; change (n : Rat) * 1 = n; grind
  rw [v] at r
  have small : ab (n : Rat) < two 1023 := by
    have a : (n : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast h
    have b : ((2 ^ 53 : Nat) : Rat) < two 1023 := by decide +kernel
    have := natCast_nonneg n
    unfold ab; grind
  have l := lift_round small r.1 r.2
  exact ⟨l.1, rounds_exact l.2 ⟨n, 0, by omega, by omega, by decide, v.symm⟩⟩

theorem rounds_nonneg {x r : Rat} (h : Rounds x r) (h0 : 0 ≤ x) : 0 ≤ r := by
  by_cases e : x = 0
  · subst e; rw [rounds_exact h rep_zero]; exact Rat.le_refl
  · exact rounds_mono (rounds_self rep_zero) h (by grind)

/-- Conversion to an unsigned integer truncates, which is floor for nonnegative values. -/
theorem trunc_spec {a : Float} (h : a.isFinite = true) (h0 : 0 ≤ val a) (h1 : val a < two 63) :
    (a.toUInt64.toNat : Rat) ≤ val a ∧ val a < a.toUInt64.toNat + 1 := by
  have k := fin_ok h
  have e : a.toUInt64 = a.toModel.unpack.toUInt64 := rfl
  rw [e]
  unfold val at h0 h1 ⊢
  generalize a.toModel.unpack = u at *
  match u, k with
  | .zero s, _ =>
    have : (UnpackedFloat.zero s).toUInt64.toNat = 0 := rfl
    rw [this]; change (0 : Rat) ≤ 0 ∧ (0 : Rat) < 0 + 1; decide +kernel
  | .finite .negative m e hm, k =>
    have := canon_pos k; simp only [uval] at h0; exfalso; grind
  | .finite .positive m e hm, k =>
    simp only [uval] at h1 ⊢
    -- the truncated magnitude, before clamping
    obtain ⟨t, ht, t1, t2⟩ : ∃ t : Nat, roundToInt .positive m e = (t : Int) ∧
        (t : Rat) ≤ m * two e ∧ (m : Rat) * two e < t + 1 := by
      by_cases he : 0 ≤ e
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
        refine ⟨m * 2 ^ n, ?_, ?_⟩
        · have z : roundToInt .positive m (n : Int) =
              (((ExtendedMantissa.mk (m <<< ((n : Int) - 0).toNat) false false) >>>
                (0 - ((n : Int) - (((n : Int) - 0).toNat : Int))).toNat).mantissa : Int) := rfl
          rw [z, shiftn_mantissa, show ((n : Int) - 0).toNat = n by omega,
            show (0 - ((n : Int) - (n : Int))).toNat = 0 by omega, Nat.shiftLeft_eq]
          simp
        · rw [two_nat, ← Rat.natCast_mul]; constructor <;> grind
      · obtain ⟨n, hn⟩ : ∃ n : Nat, (-e).toNat = n := ⟨_, rfl⟩
        have en : e = -(n : Int) := by omega
        subst en
        refine ⟨m / 2 ^ n, ?_, ?_⟩
        · have z : roundToInt .positive m (-(n : Int)) =
              (((ExtendedMantissa.mk (m <<< (-(n : Int) - 0).toNat) false false) >>>
                (0 - (-(n : Int) - ((-(n : Int) - 0).toNat : Int))).toNat).mantissa : Int) := rfl
          rw [z, shiftn_mantissa, show (-(n : Int) - 0).toNat = 0 by omega,
            show (0 - (-(n : Int) - ((0 : Nat) : Int))).toNat = n by omega]
          simp
        · have p := two_pos (-(n : Int))
          have c : ((2 ^ n : Nat) : Rat) * two (-(n : Int)) = 1 := by
            rw [← two_nat, ← two_add, show (n : Int) + -(n : Int) = 0 by omega]; decide +kernel
          have q1 : (((m / 2 ^ n) * 2 ^ n : Nat) : Rat) ≤ m := by
            exact_mod_cast Nat.div_mul_le_self m (2 ^ n)
          have q2 : (m : Rat) < (((m / 2 ^ n + 1) * 2 ^ n : Nat) : Rat) := by
            exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).1 (Nat.lt_succ_self _)
          rw [Rat.natCast_mul] at q1 q2
          rw [Rat.natCast_add] at q2
          have r1 := Rat.mul_le_mul_of_nonneg_right q1 (Rat.le_of_lt p)
          have r2 := Rat.mul_lt_mul_of_pos_right q2 p
          rw [Rat.mul_assoc, c] at r1 r2
          constructor <;> grind
    have small : t < 2 ^ 63 := by
      have a : (t : Rat) < ((2 ^ 63 : Nat) : Rat) := by
        rw [← show two 63 = ((2 ^ 63 : Nat) : Rat) from two_nat 63]; grind
      exact_mod_cast a
    have f : (UnpackedFloat.finite .positive m e hm).toUInt64.toNat = t := by
      change (UInt64.ofNatClamp (roundToInt .positive m e).toNat).toNat = t
      rw [ht, Int.toNat_natCast]
      exact UInt64.toNat_ofNatClamp_of_lt (by change t < 2 ^ 64; omega)
    rw [f]; exact ⟨t1, t2⟩

/-- For fewer than 2⁴⁰ planned ads, f64 flooring matches exact integer division unless
`planned * pct` is a multiple of 100. In that case it is exact or one too low. -/
theorem floor_characterised (n p : Nat) (hn : n < 2 ^ 40) (hp : p ≤ 100) :
    (n * p % 100 ≠ 0 → keptFloor n p = n * p / 100) ∧
      (keptFloor n p = n * p / 100 ∨ keptFloor n p + 1 = n * p / 100) := by
  have a := ofNat_exact (n := n) (by omega)
  have b := ofNat_exact (n := p) (by omega)
  let x : Env := fun i => if i = 0 then some (UInt64.ofNat n).toFloat else
    if i = 1 then some (UInt64.ofNat p).toFloat else none
  let y : Nat → Rat := fun i => if i = 0 then n else if i = 1 then p else 0
  let s : Nat → Bd := fun i => if i = 0 then ⟨two 40, 0⟩ else if i = 1 then ⟨100, 0⟩ else ⟨0, 0⟩
  let e : Ex := .mul (.inp 0) (.div (.inp 1) 100.0 100)
  have nn := natCast_nonneg n
  have pn := natCast_nonneg p
  have cn : (n : Rat) ≤ two 40 := by
    rw [show two 40 = ((2 ^ 40 : Nat) : Rat) from two_nat 40]; exact_mod_cast Nat.le_of_lt hn
  have cp : (p : Rat) ≤ 100 := by exact_mod_cast hp
  have hi : ∀ i, Approx ((x i).getD 0) (y i) (s i) := by
    intro i; simp only [x, y, s]; split
    · exact ⟨a.1, by simp only [Option.getD]; rw [a.2]; unfold ab; grind, by unfold ab; grind⟩
    · split
      · exact ⟨b.1, by simp only [Option.getD]; rw [b.2]; unfold ab; grind, by unfold ab; grind⟩
      · exact approx_zero (b := ⟨0, 0⟩) Rat.le_refl Rat.le_refl
  have hz : ∀ i, x i = none → y i = 0 := by
    intro i; simp only [x, y]; split
    · simp
    · split <;> simp
  have hok : e.ok s = true ∧ (e.bd s).err ≤ 1 / 1000 := by decide +kernel
  have r := analysis_sound x y s hi hz e hok.1
  obtain ⟨r1, r2, _⟩ := r
  have r2 := Rat.le_trans r2 hok.2
  generalize hf : e.run x = f at r1 r2
  have hf' : keptFloor n p = f.toUInt64.toNat := by rw [← hf]; rfl
  have hq : e.ideal y = (n : Rat) * (p / 100) := rfl
  rw [hq] at r2
  have dm : ((n * p : Nat) : Rat) = 100 * ((n * p / 100 : Nat) : Rat) + ((n * p % 100 : Nat) : Rat) := by
    exact_mod_cast congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod (n * p) 100).symm
  rw [Rat.natCast_mul] at dm
  have hv : (n : Rat) * (p / 100) = ((n * p / 100 : Nat) : Rat) + ((n * p % 100 : Nat) : Rat) / 100 := by
    grind
  rw [hv] at r2
  generalize hd : n * p / 100 = d at *
  have hr := Nat.mod_lt (n * p) (show 0 < 100 by decide)
  generalize n * p % 100 = m at *
  have m1 : (m : Rat) ≤ 99 := by exact_mod_cast (by omega : m ≤ 99)
  have m0 := natCast_nonneg m
  have d0 := natCast_nonneg d
  have dub : (d : Rat) ≤ two 41 := by
    rw [show two 41 = ((2 ^ 41 : Nat) : Rat) from two_nat 41]
    have : d ≤ 2 ^ 41 := by
      rw [← hd]
      have := Nat.mul_le_mul (Nat.le_of_lt hn) hp
      omega
    exact_mod_cast this
  have big : two 41 + 2 < two 63 := by decide +kernel
  rw [hf']
  by_cases neg : 0 ≤ val f
  · obtain ⟨t1, t2⟩ := trunc_spec r1 neg (by unfold ab at r2; grind)
    generalize f.toUInt64.toNat = t at *
    have up : t < d + 1 := by
      have : (t : Rat) < ((d + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; unfold ab at r2; grind
      exact_mod_cast this
    have lo : d < t + 2 := by
      have : (d : Rat) < ((t + 2 : Nat) : Rat) := by rw [Rat.natCast_add]; unfold ab at r2; grind
      exact_mod_cast this
    refine ⟨fun hm => ?_, by omega⟩
    have m2 : (1 : Rat) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have : d < t + 1 := by
      have : (d : Rat) < ((t + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; unfold ab at r2; grind
      exact_mod_cast this
    omega
  · -- the product of nonnegative factors is nonnegative
    exfalso; apply neg
    have c : (100.0 : Float).isFinite = true ∧ val 100.0 = 100 := by decide +kernel
    have inv : (0 : Rat) ≤ 1 / 100 ∧ (1 : Rat) / 100 ≤ 1 := by decide +kernel
    have e1 : val (UInt64.ofNat p).toFloat / val 100.0 = p * (1 / 100) := by
      rw [b.2, c.2]; grind
    have q0 : 0 ≤ (p : Rat) * (1 / 100) := Rat.mul_nonneg pn inv.1
    have q1 : (p : Rat) * (1 / 100) ≤ 1 := by grind
    have lim : 2 * two 40 < two 1023 ∧ (1 : Rat) < two 1023 := by decide +kernel
    have dv := div_rounds b.1 c.1 (by rw [c.2]; decide) (by rw [e1]; unfold ab; grind)
    rw [e1] at dv
    have dd := rounds_double dv.2
    have q2 := rounds_nonneg dv.2 q0
    have he : e.run x = (UInt64.ofNat n).toFloat * ((UInt64.ofNat p).toFloat / 100.0) := rfl
    rw [← hf, he]
    clear he
    generalize (UInt64.ofNat p).toFloat / 100.0 = g at *
    have g2 : val g ≤ 2 := by unfold ab at dd; grind
    have m2 : 0 ≤ (n : Rat) * val g := Rat.mul_nonneg nn q2
    have m3 : (n : Rat) * val g ≤ two 40 * 2 := by
      have x1 := Rat.mul_le_mul_of_nonneg_left g2 nn
      have x2 := Rat.mul_le_mul_of_nonneg_right cn (show (0 : Rat) ≤ 2 by decide)
      grind
    have mr := mul_rounds a.1 dv.1 (by rw [a.2]; unfold ab; grind)
    rw [a.2] at mr
    exact rounds_nonneg mr.2 m2

/-- For up to 49 planned ads and every permitted percentage below 100, flooring is exact at
multiples of 100 too, hence everywhere. -/
theorem floor_exact_small (n p : Nat) (hn : n < 50) (h1 : 50 ≤ p) (h2 : p < 100) :
    keptFloor n p = n * p / 100 := by
  by_cases h : n * p % 100 = 0
  · have := (by decide +kernel : ∀ n < 50, ∀ k < 50, n * (50 + k) % 100 = 0 →
      keptFloor n (50 + k) = n * (50 + k) / 100) n hn (p - 50) (by omega)
    rw [show 50 + (p - 50) = p by omega] at this; exact this h
  · exact (floor_characterised n p (by omega) (by omega)).1 h

/-- 58% of 50 is exactly 29, but the f64 product is just below 29 and floors to 28. -/
theorem floor_boundary : 50 * 58 / 100 = 29 ∧ 50 * 58 % 100 = 0 ∧ keptFloor 50 58 = 28 := by
  decide +kernel

/-! ## 6. A whole pool -/

/-- Descending stable sort with the source comparator. -/
def sortF {α : Type} (key : α → Float) (l : List α) : List α :=
  l.mergeSort (fun a b => cmpDesc (key a) (key b) != .gt)

/-- Sorting by approximate finite keys equals sorting by ideal keys, when distinct entries are
separated by more than twice the error. -/
theorem sortF_agrees {α : Type} (pool : List α) (f : α → Float) (g : α → Rat) (e : Rat)
    (approx : ∀ a ∈ pool, (f a).isFinite = true ∧ ab (val (f a) - g a) ≤ e)
    (separated : ∀ a ∈ pool, ∀ b ∈ pool, a = b ∨ 2 * e < ab (g a - g b)) :
    sortF f pool = pool.mergeSort (fun a b => decide (g a ≥ g b)) := by
  have m := List.map_mergeSort (f := id) (l := pool)
    (r := fun a b => cmpDesc (f a) (f b) != .gt) (s := fun a b => decide (g a ≥ g b)) (by
      intro a ha b hb
      simp only [id]
      have h1 := approx a ha
      have h2 := approx b hb
      have c := (cmpDesc_exact h1.1 h2.1).2.2
      have k : cmpDesc (f a) (f b) = .gt ↔ g a < g b := by
        rw [c]
        rcases separated a ha b hb with h | h
        · subst h; exact ⟨fun h => by grind, fun h => by grind⟩
        · have h3 := h1.2
          have h4 := h2.2
          unfold ab at *; constructor <;> intro _ <;> grind
      by_cases h : g a < g b
      · have n : ¬ g a ≥ g b := by grind
        rw [k.2 h, decide_eq_false n]; rfl
      · have n : g a ≥ g b := by grind
        have t : cmpDesc (f a) (f b) ≠ .gt := fun x => h (k.1 x)
        rw [decide_eq_true n]; exact bne_iff_ne.2 t)
  simpa [sortF] using m

theorem map_sort {α β : Type} (f : α → β) (key : β → Rat) (l : List α) :
    (l.mergeSort (fun a b => decide (key (f a) ≥ key (f b)))).map f =
      (l.map f).mergeSort (fun a b => decide (key a ≥ key b)) :=
  List.map_mergeSort (fun _ _ _ _ => rfl)

/-- A fresh ordinary candidate: no cached score, cold-start lift or exploration bonus. -/
structure Cand where
  id : Nat
  author : Nat
  ctx : Context
  x : Env
  conversation : Nat

/-- The corresponding candidate in the exact-rational model of Ranking.lean. -/
def Cand.post (c : Cand) : Post :=
  {id := c.id, author := c.author, ctx := c.ctx, heads := heads c.x, conversation := c.conversation}

def Cand.baseF (c : Cand) : Float := offsetF (rawF c.ctx c.x)

/-- `author_pool_counts`: earlier same-author entries in the machine-sorted pool. -/
def earlierF (pool : List Cand) (c : Cand) : Nat :=
  (((sortF Cand.baseF pool).takeWhile (·.id != c.id)).filter (·.author == c.author)).length

def finalF (pool : List Cand) (c : Cand) : Float := scoreF c.ctx (earlierF pool c) c.x

def orderedF (pool : List Cand) : List Cand := sortF (finalF pool) pool

theorem strength_post (c : Cand) : strength c.post = base c.ctx (heads c.x) none := rfl

/-- Machine author indices equal the model's when base scores are separated. -/
theorem earlier_agrees (pool : List Cand) (hb : ∀ c ∈ pool, Bounded c.x)
    (seam : ∀ c ∈ pool, raw c.ctx (heads c.x) < -rawErr ∨ rawErr ≤ raw c.ctx (heads c.x))
    (sep : ∀ a ∈ pool, ∀ b ∈ pool, a = b ∨ 2 * baseErr < ab (strength a.post - strength b.post))
    (c : Cand) : earlierF pool c = earlier c.post (pool.map Cand.post) := by
  have s := sortF_agrees pool Cand.baseF (fun c => strength c.post) baseErr
    (fun a ha => by
      have r := offset_refines (raw_refines a.ctx a.x (hb a ha)) (seam a ha)
      exact ⟨r.1, r.2.1⟩) sep
  have m := map_sort Cand.post strength pool
  have hbf : before = fun a b => decide (strength a ≥ strength b) := by funext a b; rw [before]
  unfold earlierF earlier
  rw [s, hbf, ← m, List.takeWhile_map, List.filter_map, List.length_map]
  generalize pool.mergeSort _ = l
  simp only [Function.comp_def, Cand.post]

/-- **Order preservation for a pool.** With bounded inputs, raw sums off the zero seam, and both
ideal base scores and ideal final scores separated, the f64 pipeline (weighted sum, offset, first
sort, author index, multipliers, final sort) returns exactly `Ranking.ordered`. -/
theorem machine_order (pool : List Cand) (hb : ∀ c ∈ pool, Bounded c.x)
    (seam : ∀ c ∈ pool, raw c.ctx (heads c.x) < -rawErr ∨ rawErr ≤ raw c.ctx (heads c.x))
    (sepBase : ∀ a ∈ pool, ∀ b ∈ pool, a = b ∨ 2 * baseErr < ab (strength a.post - strength b.post))
    (sepFinal : ∀ a ∈ pool, ∀ b ∈ pool, a = b ∨
      2 * scoreErr < ab (value (pool.map Cand.post) a.post - value (pool.map Cand.post) b.post)) :
    (orderedF pool).map Cand.post = ordered (pool.map Cand.post) := by
  have hf (a : Cand) : finalF pool a = scoreF a.ctx (earlier a.post (pool.map Cand.post)) a.x := by
    unfold finalF; rw [earlier_agrees pool hb seam sepBase a]
  have s := sortF_agrees pool (finalF pool) (fun c => value (pool.map Cand.post) c.post) scoreErr
    (fun a ha => by
      have r := score_refines a.ctx (earlier a.post (pool.map Cand.post)) a.x (hb a ha) (seam a ha)
      have v : value (pool.map Cand.post) a.post = adjusted a.ctx (base a.ctx (heads a.x) none)
          (earlier a.post (pool.map Cand.post)) := by
        unfold value; rw [strength_post]; simp only [Cand.post]
      simp only [hf, v]
      exact ⟨r.1, r.2.1⟩) sepFinal
  have m := map_sort Cand.post (value (pool.map Cand.post)) pool
  have k : (pool.map Cand.post).filter (·.keepAfterRank) = pool.map Cand.post := by
    apply List.filter_eq_self.2
    intro p hp; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp; simp only [Cand.post]
  unfold orderedF ordered
  rw [s, m, k]

/-- Two posts from one author, weaker first. The first sort, the author index and the
multipliers all matter. -/
def weak : Cand := ⟨1, 7, {}, env [(0, 0.2)], 1⟩
def strong : Cand := ⟨2, 7, {}, env [(0, 0.3)], 2⟩

theorem demo_values :
    value ([weak, strong].map Cand.post) weak.post = adjusted {} (strength weak.post) 1 ∧
      value ([weak, strong].map Cand.post) strong.post = adjusted {} (strength strong.post) 0 := by
  have h := pool_order strong.post weak.post (by decide) rfl (by decide +kernel)
  unfold value
  simp only [List.map]
  rw [h.1, h.2]; exact ⟨rfl, rfl⟩

/-- The hypotheses of `machine_order` are satisfiable, and the f64 order here is `[2, 1]`. -/
theorem machine_order_demo : (orderedF [weak, strong]).map Cand.post = [strong.post, weak.post] := by
  have sep : ∀ g : Cand → Rat, ∀ e : Rat, e < ab (g weak - g strong) →
      ∀ a ∈ [weak, strong], ∀ b ∈ [weak, strong], a = b ∨ e < ab (g a - g b) := by
    intro g e h a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr h
    · right; unfold ab at *; grind
    · exact .inl rfl
  rw [machine_order [weak, strong]]
  · have v := demo_values
    have n : ¬ value ([weak, strong].map Cand.post) weak.post ≥
        value ([weak, strong].map Cand.post) strong.post := by
      rw [v.1, v.2]; decide +kernel
    simp only [List.map] at n ⊢
    have f1 : weak.post.keepAfterRank = true := rfl
    have f2 : strong.post.keepAfterRank = true := rfl
    simp only [ordered, List.filter, f1, f2]
    simp [n]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact env_bounded (by decide +kernel)
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide +kernel
  · exact sep (fun c => strength c.post) _ (by decide +kernel)
  · exact sep (fun c => value ([weak, strong].map Cand.post) c.post) _ (by
      simp only [demo_values.1, demo_values.2]; decide +kernel)

end ForYou.Numerics
