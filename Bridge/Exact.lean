import Bridge.Default

/-! Exact rational arithmetic, and the hand-written `ForYou` definitions. -/
namespace Bridge
open Src

/-- Exact arithmetic. `powf` is defined for natural exponents only and is `0`
elsewhere. There are no infinities or NaN: `negInf` is a placeholder that no
theorem below reads. -/
def rat : FloatModel Rat where
  lit m e := (m : Rat) / (10 : Rat) ^ e
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := decide (a < b)
  le a b := decide (a ≤ b)
  eq a b := decide (a = b)
  max a b := if a ≤ b then b else a
  min a b := if a ≤ b then a else b
  powf x y := if y.den = 1 ∧ 0 ≤ y.num then x ^ y.num.toNat else 0
  finite _ := true
  nan _ := false
  negInf := 0
  ofInt n := (n : Rat)
  total a b := if a < b then .lt else if a = b then .eq else .gt
  sum0 := 0

theorem rat_unit : UnitOrdered rat := by
  show decide _ = true
  decide +kernel

/-- Effective predictions of the hand-written model: missing means zero. -/
def Inputs.heads (c : Inputs Rat) : ForYou.Heads :=
  let p := c.phoenix_scores
  { favorite := p.favorite_score.getD 0, reply := p.reply_score.getD 0
    retweet := p.retweet_score.getD 0, photo_expand := p.photo_expand_score.getD 0
    video_open := p.video_open_score.getD 0, click := p.click_score.getD 0
    open_link := p.open_link_score.getD 0, profile_click := p.profile_click_score.getD 0
    vqv := p.vqv_score.getD 0, share := p.share_score.getD 0
    share_via_dm := p.share_via_dm_score.getD 0
    share_via_copy_link := p.share_via_copy_link_score.getD 0
    dwell := p.dwell_score.getD 0, quote := p.quote_score.getD 0
    quoted_click := p.quoted_click_score.getD 0, quoted_vqv := p.quoted_vqv_score.getD 0
    dwell_time := p.dwell_time.getD 0, click_dwell_time := p.click_dwell_time.getD 0
    home_video_continuation_secs := p.home_video_continuation_secs.getD 0
    user_video_continuation_secs := c.user_video_continuation_secs.getD 0
    home_profile_visit_secs := p.home_profile_visit_secs.getD 0
    follow_author := p.follow_author_score.getD 0
    not_interested := p.not_interested_score.getD 0
    block_author := p.block_author_score.getD 0, mute_author := p.mute_author_score.getD 0
    report := p.report_score.getD 0, not_dwelled := p.not_dwelled_score.getD 0
    post_unexplored := p.post_unexplored_score.getD 0
    post_video := p.post_video_score.getD 0, grok_analyze := p.grok_analyze_score.getD 0
    future_time_5m_centered_secs := c.future_time_5m_centered_secs.getD 0
    completion := p.completion_score.getD 0 }

/-- A model context describing the same post. -/
def Describes (x : ForYou.Context) (c : Inputs Rat) : Prop :=
  x.reply = c.is_reply ∧ x.repost = c.is_retweet ∧
  (x.follows && x.followsBack) = c.is_mutual_follow_author

theorem prod_getD (a b : Option Rat) :
    (prod rat a b).getD 0 = a.getD 0 * b.getD 0 := by
  cases a <;> cases b <;> simp [prod, rat]

theorem term_rat (a : Option Rat) (w : Rat) : term rat a w = a.getD 0 * w := by
  cases a with
  | none =>
    have h0 : rat.lit 0 1 = 0 := by decide +kernel
    show rat.lit 0 1 * w = 0 * w
    rw [h0]
  | some a => rfl

theorem replyWeight_rat (x : ForYou.Context) (c : Inputs Rat) (h : Describes x c) :
    replyWeight rat (defaults rat) c = ForYou.replyWeight x := by
  obtain ⟨h1, h2, h3⟩ := h
  have h5 : (defaults rat).reply = 5 := by decide +kernel
  have h15 : (defaults rat).bidirectional_follow_reply_weight_boost = 15 := by decide +kernel
  simp only [replyWeight, boosted, h5, h15, ForYou.replyWeight, ForYou.original, h1, h2, ← h3]
  have hb' : rat.eq 15 (rat.lit 0 1) = false := by decide +kernel
  simp only [hb']
  show (if _ then (5:Rat) + 15 else 5) = _
  cases c.is_reply <;> cases c.is_retweet <;> cases x.follows <;> cases x.followsBack <;> rfl

theorem dwellWeight_rat (c : Inputs Rat) : dwellWeight rat (defaults rat) c = 0.05 := by
  have hb : rat.eq (defaults rat).bidirectional_follow_dwell_weight_boost (rat.lit 0 1) = true := by
    decide +kernel
  have h5 : (defaults rat).dwell = 0.05 := by decide +kernel
  simp [dwellWeight, boosted, hb, h5]

/-- The parsed defaults are the constants used in `ForYou.raw`. -/
theorem defaults_rat :
    (defaults rat).favorite = 0.708 ∧
    (defaults rat).retweet = 1 ∧
    (defaults rat).photo_expand = 0.05 ∧
    (defaults rat).video_open = 0 ∧
    (defaults rat).click = 0.274 ∧
    (defaults rat).open_link = 0.2 ∧
    (defaults rat).profile_click = 0 ∧
    (defaults rat).vqv = 0 ∧
    (defaults rat).share = 2.118 ∧
    (defaults rat).share_via_dm = 5 ∧
    (defaults rat).share_via_copy_link = 20 ∧
    (defaults rat).quote = 7 ∧
    (defaults rat).quoted_click = 0.05 ∧
    (defaults rat).quoted_vqv = 0 ∧
    (defaults rat).cont_dwell_time = 0.0075 ∧
    (defaults rat).cont_click_dwell_time = 0.385 ∧
    (defaults rat).video_continuation = 0.005 ∧
    (defaults rat).user_video_continuation = 0 ∧
    (defaults rat).profile_visit_secs = 0.01 ∧
    (defaults rat).follow_author = 4 ∧
    (defaults rat).not_interested = -61.8 ∧
    (defaults rat).block_author = -31.2 ∧
    (defaults rat).mute_author = -58.8 ∧
    (defaults rat).report = -234 ∧
    (defaults rat).not_dwelled = -0.02 ∧
    (defaults rat).post_unexplored = 0.02 ∧
    (defaults rat).post_video = 25 ∧
    (defaults rat).grok_analyze = 0 ∧
    (defaults rat).future_time_5m = 0.000225 ∧
    (defaults rat).completion = 0 := by
  decide +kernel

theorem raw_exact (x : ForYou.Context) (c : Inputs Rat) (h : Describes x c) :
    weightedSum rat (defaults rat) c = ForYou.raw x c.heads := by
  have hinc : (defaults rat).post_unexplored_include_out_of_network = true := rfl
  have hz : rat.lit 0 1 = 0 := by decide +kernel
  have h1 : rat.lit 10 1 = 1 := by decide +kernel
  have hf : ∀ x, rat.finite x = true := fun _ => rfl
  have ha : ∀ x y, rat.add x y = x + y := fun _ _ => rfl
  have hm : ∀ x y, rat.mul x y = x * y := fun _ _ => rfl
  have hs : rat.sum0 = 0 := rfl
  simp only [weightedSum, terms, List.map, List.foldl, prod_getD, term_rat, futureTerm,
    replyWeight_rat x c h, dwellWeight_rat, hinc, Bool.true_or, ite_true, defaults_rat, hz, h1,
    hf, ha, hm, hs, ite_self, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add,
    Rat.mul_one, ForYou.raw, ForYou.interactions, ForYou.attention,
    ForYou.feedback, ForYou.other, Inputs.heads]
  grind

theorem offset_exact (x : Rat) : offsetSpec rat (defaults rat) x = ForYou.offset x := by
  have ht : offTotal rat (defaults rat) = 456.29 := by decide +kernel
  have hn : offNegative rat (defaults rat) = 385.82 := by decide +kernel
  have h0 : rat.lit 0 1 = 0 := by decide +kernel
  have h1 : rat.lit 1 3 = 0.001 := by decide +kernel
  have he : rat.eq 456.29 0 = false := by decide +kernel
  simp only [offsetSpec, ht, hn, h0, h1, he, ForYou.offset]
  simp [rat]

end Bridge
