import Scoring

/-!
From a Home Mixer pool to served scores, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

`Scoring.lean` models each function. This file composes them at the published
settings: request building, `rank` without a DPP context, and the reply merge.
`ranker_serves_value` identifies the result with `value` from `Ranking.lean`
for any pool. The rest uses that identity to study one effect: the session-time
term is centered on the pool mean, so a post can move the order of two others.

Exact rationals. See notes/ScoreComposition.md for the source map and limits.
-/
namespace ForYou.ScoreComposition
open ForYou.Scoring
set_option maxHeartbeats 2000000

/-! ## Published settings -/

/-- vm-ranker/params.rs. checks/ScoreComposition.py compares every field. -/
def published : VmParams Rat where
  weights := defaults
  mode := "weighted"
  exponent := 0
  power_offset := 0
  bias := 0
  sigma := 0
  ctx := { topic_oon := 0.5, new_user_age_secs := 0, new_user_oon := 0.00001, oon := 0.75
           oon_engagement := -1, oon_dwell := -1, in_engagement := -1, in_dwell := -1 }
  exclude_ineligible := true
  compute := true
  demotion_enabled := false
  demotion_multiplier := 0.3
  demotion_repost_ratio := 0.07
  demotion_min_likes := 50
  demotion_open_link_ratio := 1.5
  demotion_reference := 35
  demotion_both := false
  dedup_enabled := true
  dedup_md5 := true
  critic_weight := 0
  critic_top_k := 200

theorem published_weights (m : Libm Rat) (sign : String → Rat) : weightsFrom m published sign = defaults := by
  unfold weightsFrom
  rw [perturbation_off _ _ _ _ (by decide +kernel)]
  have h : rmax (0 : Rat) minPowerOffset = 0.01 := by decide +kernel
  simp only [setMultiplicative, published, rat_fin, ite_true, h]
  rfl

theorem published_context (viewer : Nat) (now : Int) (following : Nat) :
    scoringContext published.ctx false viewer now following = { effective_oon_weight := 0.75 } := by
  have h : ¬ (0 : Rat) ≤ -1 := by decide +kernel
  unfold scoringContext
  rw [new_user_default_off _ rfl]
  simp [classFactors, published, h]

/-! ## The formal post for a ranker candidate -/

/-- The predictions the value model reads, after ineligible heads are cleared
and the viewer's debias heads are applied. -/
def effective (m : Libm Rat) (bias : List (HeadBias Rat)) (c : RankCand Rat) : Scores Rat :=
  (recenter m bias { phoenix_scores := excludeHeads c.payload (c.phoenix_scores.getD {}) }).phoenix_scores

def sessionSecs (c : RankCand Rat) : Option Rat := c.phoenix_scores.bind (·.home_future_time_5m_secs)

/-- Mean predicted session time over the posts that have one. -/
def sessionMean (cs : List (RankCand Rat)) : Option Rat :=
  let xs := cs.filterMap sessionSecs
  if xs.length > 0 then some (xs.foldl (· + ·) 0 / ((xs.length : Int) : Rat)) else none

def centered (cs : List (RankCand Rat)) (c : RankCand Rat) : Rat :=
  match sessionSecs c, sessionMean cs with
  | some x, some mean => x - mean
  | _, _ => 0

/-- A missing prediction reads as 0 here. That is exact for every term at the
published weights, except session time, which `centered` handles. -/
def toHeads (s : Scores Rat) (z : Rat) : Heads where
  favorite := s.favorite_score.getD 0
  reply := s.reply_score.getD 0
  retweet := s.retweet_score.getD 0
  photo_expand := s.photo_expand_score.getD 0
  video_open := s.video_open_score.getD 0
  click := s.click_score.getD 0
  open_link := s.open_link_score.getD 0
  profile_click := s.profile_click_score.getD 0
  vqv := s.vqv_score.getD 0
  share := s.share_score.getD 0
  share_via_dm := s.share_via_dm_score.getD 0
  share_via_copy_link := s.share_via_copy_link_score.getD 0
  dwell := s.dwell_score.getD 0
  quote := s.quote_score.getD 0
  quoted_click := s.quoted_click_score.getD 0
  quoted_vqv := s.quoted_vqv_score.getD 0
  dwell_time := s.dwell_time.getD 0
  click_dwell_time := s.click_dwell_time.getD 0
  home_video_continuation_secs := s.home_video_continuation_secs.getD 0
  home_profile_visit_secs := s.home_profile_visit_secs.getD 0
  follow_author := s.follow_author_score.getD 0
  not_interested := s.not_interested_score.getD 0
  block_author := s.block_author_score.getD 0
  mute_author := s.mute_author_score.getD 0
  report := s.report_score.getD 0
  not_dwelled := s.not_dwelled_score.getD 0
  post_unexplored := s.post_unexplored_score.getD 0
  post_video := s.post_video_score.getD 0
  grok_analyze := s.grok_analyze_score.getD 0
  future_time_5m_centered_secs := z
  completion := s.completion_score.getD 0

def context (c : RankCand Rat) : Context :=
  { follows := c.in_network, followsBack := c.is_mutual_follow_author, reply := c.is_reply, repost := c.is_retweet }

def toPost (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) (c : RankCand Rat)
    (target : Option Rat) : Post where
  id := c.tweet_id
  author := c.author_id
  ctx := context c
  heads := toHeads (effective m bias c) (centered cs c)
  cache := c.weighted_score
  target := target
  conversation := 0

def bases (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) : List Rat :=
  cs.map fun c => ForYou.base (context c) (toHeads (effective m bias c) (centered cs c)) c.weighted_score

/-- The lift target of post `i`, given the first lift drawn and all scores.
A rank outside the pool gives none. -/
def targetOf (first : Option (Nat × Nat)) (s : List Rat) (i : Nat) : Option Rat :=
  first.bind fun (j, r) => if i = j then (sortDesc s)[r]? else none

/-- Only the first candidate with a cold-start rank gets a target. -/
def firstRank (cs : List (RankCand Rat)) : Option (Nat × Nat) :=
  cs.zipIdx.findSome? fun (c, i) => c.cold_start_lift_to_rank.map fun r => (i, r)

/-- The pool of `Ranking.lean` posts that a ranker request stands for. -/
def posts (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) : List Post :=
  cs.zipIdx.map fun (c, i) => toPost m bias cs c (targetOf (firstRank cs) (bases m bias cs) i)

/-! ## The bridge -/

/-- What a model input must share with a post for the two scores to agree. -/
structure Matches (m : Libm Rat) (x : Cand Rat) (p : Post) : Prop where
  base : baseWeighted m defaults x = ForYou.base p.ctx p.heads p.cache
  author : x.author_id = p.author
  net : oonApplies defaults x = (!p.ctx.follows || p.ctx.reply || p.ctx.repost)
  bonus : x.author_exploration_bonus = 0

theorem map_of_matches {β : Type} {xs : List (Cand Rat)} {pool : List Post} (hl : xs.length = pool.length)
    (f : Cand Rat → β) (g : Post → β)
    (h : ∀ (i : Nat) x p, xs[i]? = some x → pool[i]? = some p → f x = g p) : xs.map f = pool.map g := by
  apply List.ext_getElem (by simpa using hl)
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  simp only [List.getElem_map]
  exact h i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)

/-- `compute_value_scores` at the published settings is `value`, for any pool of
matching inputs with distinct ids and matching cold-start targets. -/
theorem scores_of_matches (m : Libm Rat) (hm : IntPow m) (xs : List (Cand Rat)) (pool : List Post)
    (hl : xs.length = pool.length) (hn : (pool.map (·.id)).Nodup)
    (h : ∀ (i : Nat) x p, xs[i]? = some x → pool[i]? = some p → Matches m x p)
    (hc : coldStart xs (pool.map fun p => ForYou.base p.ctx p.heads p.cache) = pool.map strength) :
    (valueScores m defaults { effective_oon_weight := 0.75 } xs).scores = pool.map (value pool) := by
  have hw := map_of_matches hl (baseWeighted m defaults) (fun p => ForYou.base p.ctx p.heads p.cache)
    fun i x p a b => (h i x p a b).base
  have ha := map_of_matches hl (·.author_id) (·.author) fun i x p a b => (h i x p a b).author
  have hb : List.zipWith (fun s (c : Cand Rat) => addBonus s c.author_exploration_bonus defaults)
      (pool.map fun p => ForYou.base p.ctx p.heads p.cache) xs = pool.map fun p => ForYou.base p.ctx p.heads p.cache := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.length_map] at h2
    have := (h i _ _ (List.getElem?_eq_getElem (hl ▸ h2)) (List.getElem?_eq_getElem h2)).bonus
    simp [addBonus, this]
  have pre : defaults.multiplier_pre_offset = false := rfl
  have on : defaults.enable_author_diversity = true := rfl
  simp only [valueScores, valueScoresWith, pre, Bool.false_eq_true, ite_false, hw, hb, hc, multipliers, on,
    ite_true, ha]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < pool.length
  · have hx : i < xs.length := hl ▸ hi
    have k := h i _ _ (List.getElem?_eq_getElem hx) (List.getElem?_eq_getElem hi)
    simp only [zip3, List.getElem?_zipWith, List.zip, List.getElem?_map, earlier_agrees pool hn i hi,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hx, Option.map_some]
    congr 1
    have cls (c : Cand Rat) (s : Rat) :
        classFactorScore defaults { effective_oon_weight := 0.75 } c s = none := by
      unfold classFactorScore
      cases c.in_network with
      | none => simp
      | some b => cases b <;> simp
    simp only [postOffset, cls, Multiplier.app, value, adjusted, rat_mul]
    congr 1
    · congr 1
      rw [diversity_closed m hm]
      rfl
    · simp only [k.net, network, rat_one]
  · have : pool.length ≤ i := by omega
    have : xs.length ≤ i := by omega
    simp [zip3, *]
    omega

/-- A cold-start lift is `lift` with a target on one post. -/
theorem cold_start_is_lift (xs : List (Cand Rat)) (s : List Rat) :
    coldStart xs s = s.zipIdx.map fun (v, i) => lift v (targetOf (firstLift xs) s i) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  unfold coldStart
  split
  · next h => cases s[k]? <;> simp [lift, targetOf, h]
  · next j r h =>
    split
    · next t v ht hv =>
      by_cases hk : k = j
      · subst hk
        have := (List.getElem?_eq_some_iff.mp hv).1
        simp only [List.getElem?_set_self this, hv, h, Option.map_some, targetOf, Option.bind_some, ite_true, ht,
          lift, Option.elim_some, rmax_rat, Rat.max_def]
        grind
      · rw [List.getElem?_set_ne (Ne.symm hk)]
        cases s[k]? <;> simp [lift, targetOf, h, hk]
    · next hno =>
      cases hs : s[k]? with
      | none => simp
      | some v =>
        by_cases hk : k = j
        · subst hk
          cases ht : (sortDesc s)[r]? with
          | none => simp [lift, targetOf, h, ht]
          | some t => exact (hno t v ht hs).elim
        · simp [lift, targetOf, h, hk]

theorem future_mean_eq (cs : List (RankCand Rat)) :
    futureMean (cs.map (candInput defaults true)) = sessionMean cs := by
  have fold (xs : List Rat) (a : Rat) (n : Nat) :
      xs.foldl (fun (a : Rat × Nat) x => (a.1 + x, a.2 + 1)) (a, n) = (xs.foldl (· + ·) a, n + xs.length) := by
    induction xs generalizing a n with
    | nil => simp
    | cons y ys ih => simp [ih]; omega
  have hs : (cs.map (candInput defaults true)).filterMap futureSecs = cs.filterMap sessionSecs := by
    rw [List.filterMap_map]
    congr 1
    funext c
    exact future_secs_eq c
  simp only [futureMean, hs, rat_add, rat_zero, fold, Nat.zero_add, sessionMean, rat_div, rat_int]
where
  future_secs_eq (c : RankCand Rat) : futureSecs (candInput defaults true c) = sessionSecs c := by
    have e (p : Option (Payload Rat)) (s : Scores Rat) :
        (excludeHeads p s).home_future_time_5m_secs = s.home_future_time_5m_secs := by
      cases p with
      | none => rfl
      | some p => simp only [excludeHeads]; split <;> split <;> split <;> rfl
    simp only [futureSecs, candInput, ite_true, e, sessionSecs]
    cases c.phoenix_scores with
    | none => rfl
    | some s => simp [Option.filter]; cases s.home_future_time_5m_secs <;> rfl

/-- The additive sum of an input is `raw` of its post. -/
theorem raw_of_input (x : Cand Rat) (k : Context) (z : Rat) (hm : x.is_mutual_follow_author = true → k.follows = true)
    (h1 : x.is_mutual_follow_author = k.followsBack) (h2 : x.is_reply = k.reply) (h3 : x.is_retweet = k.repost)
    (hz : x.future_time_5m_centered_secs.getD 0 = z) :
    weightedScore defaults x = ForYou.raw k (toHeads x.phoenix_scores z) := by
  have hr : replyWeightFor defaults x = ForYou.replyWeight k := by
    rw [reply_boost]
    cases k
    rename_i x1 x2 x3 x4
    simp only at h1 h2 h3 hm
    simp only [boostEligible, h1, h2, h3, defaults, ForYou.replyWeight, ForYou.original]
    rw [h1] at hm
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp_all <;> decide +kernel
  have hd : dwellWeightFor defaults x = 0.05 := by
    rw [dwell_boost]
    simp only [defaults]
    split <;> decide +kernel
  have hu : unexploredWeight defaults x = 0.02 := rfl
  rw [weighted_closed]
  simp only [hr, hd, hu, hz]
  simp only [toHeads, defaults, ForYou.raw, ForYou.interactions, ForYou.attention, ForYou.feedback, ForYou.other]
  simp only [ite_self]
  grind

/-- `candidate_inputs`, then centering. No author bonus is configured. -/
def centeredInputs (cs : List (RankCand Rat)) : List (Cand Rat) :=
  setFutureCentered (cs.map (candInput defaults true))

def centerWith (mean : Option Rat) (x : Cand Rat) : Cand Rat :=
  { x with future_time_5m_centered_secs := (futureSecs x).bind fun s => mean.map (s - ·) }

theorem centered_inputs_eq (cs : List (RankCand Rat)) :
    centeredInputs cs = cs.map fun c => centerWith (sessionMean cs) (candInput defaults true c) := by
  simp only [centeredInputs, setFutureCentered, List.map_map, ← future_mean_eq]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, centerWith]
  cases futureSecs (candInput defaults true c) <;>
    cases futureMean (cs.map (candInput defaults true)) <;> rfl

theorem vm_inputs (rules : Option (Nat → Rat)) (hr : ∀ r ∈ rules, ∀ a, r a = 0) (cs : List (RankCand Rat)) :
    vmInputs defaults true rules cs = centeredInputs cs := by
  have h1 : Arith.beq defaults.future_time_5m (zero : Rat) = false := by decide +kernel
  have h2 : Arith.beq defaults.user_video_continuation (zero : Rat) = true := by decide +kernel
  simp only [vmInputs, h1, h2, Bool.false_eq_true, ite_false, ite_true]
  cases rules with
  | none => rfl
  | some r =>
    have hz := hr r rfl
    simp only [centeredInputs, setFutureCentered, List.map_map]
    apply List.map_congr_left
    intro c _
    simp [Function.comp, setBonus, hz, candInput]

/-- The input at one position, with or without debias, matches its post. A
cached score makes the two choices of `bias` equivalent. -/
theorem input_matches (m : Libm Rat) (bias used : List (HeadBias Rat)) (cs : List (RankCand Rat))
    (c : RankCand Rat) (t : Option Rat) (hu : used = bias ∨ c.weighted_score.isSome)
    (hmu : c.is_mutual_follow_author = true → c.in_network = true) :
    Matches m (recenter m used (centerWith (sessionMean cs) (candInput defaults true c))) (toPost m bias cs c t) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases hw : c.weighted_score with
    | some s =>
      simp only [toPost, hw]
      exact cache_used _ _ _ s rfl hw
    | none =>
      have hb : used = bias := by simpa [hw] using hu
      subst hb
      simp only [toPost, hw, ForYou.base, Option.getD_none]
      have none' : ∀ y : Cand Rat, y.weighted_score = none → baseWeighted m defaults y = fuseHeads m defaults y := by
        intro y hy; simp [baseWeighted, hy]
      rw [none' _ hw, fuse_additive _ _ _ rfl, offset_default]
      congr 1
      refine (raw_of_input _ (context c) (centered cs c) hmu rfl rfl rfl ?_)
      simp only [recenter, centerWith, future_mean_eq.future_secs_eq, centered]
      cases sessionSecs c <;> cases sessionMean cs <;> rfl
  · simp only [oonApplies, recenter, centerWith, candInput, toPost, context, defaults]
    cases c.in_network <;> cases c.is_reply <;> cases c.is_retweet <;> rfl
  · simp [recenter, centerWith, candInput]

theorem posts_length (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) :
    (posts m bias cs).length = cs.length := by simp [posts]

theorem posts_ids (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) :
    (posts m bias cs).map (·.id) = cs.map (·.tweet_id) := by
  apply List.ext_getElem?
  intro i
  simp only [posts, List.getElem?_map, List.getElem?_zipIdx]
  cases cs[i]? <;> rfl

theorem posts_bases (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) :
    (posts m bias cs).map (fun p => ForYou.base p.ctx p.heads p.cache) = bases m bias cs := by
  apply List.ext_getElem?
  intro i
  simp only [posts, bases, List.getElem?_map, List.getElem?_zipIdx]
  cases cs[i]? <;> rfl

theorem posts_strength (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) :
    (posts m bias cs).map strength =
      (bases m bias cs).zipIdx.map fun (v, i) => lift v (targetOf (firstRank cs) (bases m bias cs) i) := by
  apply List.ext_getElem?
  intro i
  have h : (bases m bias cs)[i]? = cs[i]?.map fun c =>
      ForYou.base (context c) (toHeads (effective m bias c) (centered cs c)) c.weighted_score := by
    simp [bases]
  simp only [posts, List.getElem?_map, List.getElem?_zipIdx, h]
  cases cs[i]? <;> simp [strength, toPost]

/-- The value model stage, for inputs that did or did not get debiased. -/
theorem stage_is_value (m : Libm Rat) (hm : IntPow m) (bias used : List (HeadBias Rat)) (cs : List (RankCand Rat))
    (hu : used = bias ∨ ∀ c ∈ cs, c.weighted_score.isSome) (hn : (cs.map (·.tweet_id)).Nodup)
    (hmu : ∀ c ∈ cs, c.is_mutual_follow_author = true → c.in_network = true) :
    (valueScores m defaults { effective_oon_weight := 0.75 } ((centeredInputs cs).map (recenter m used))).scores =
      (posts m bias cs).map (value (posts m bias cs)) := by
  apply scores_of_matches m hm
  · simp [centered_inputs_eq, posts]
  · rw [posts_ids]; exact hn
  · intro i x p hx hp
    simp only [centered_inputs_eq, List.map_map, List.getElem?_map, posts, List.getElem?_zipIdx] at hx hp
    cases hc : cs[i]? with
    | none => simp [hc] at hx
    | some c =>
      simp only [hc, Option.map_some, Option.some.injEq] at hx hp
      subst hx hp
      have mem := List.mem_of_getElem? hc
      exact input_matches m bias used cs c _ (hu.imp id fun h => h c mem) (hmu c mem)
  · rw [posts_bases, posts_strength, cold_start_is_lift]
    have : firstLift ((centeredInputs cs).map (recenter m used)) = firstRank cs := by
      simp only [firstLift, firstRank, centered_inputs_eq, List.map_map, List.zipIdx_map,
        List.findSome?_map]
      rfl
    rw [this]

/-- **The published ranker is the formal value model.** `rank` without a DPP
context, at the published settings, returns `value` for every candidate, then
content dedup. This holds for any pool, predictions, cached scores, cold-start
ranks, ineligible heads and debias heads, whatever the request asks to see.

The hypotheses: post ids are distinct, the request has no topic, no author
bonus is configured, and a mutual follow is in network. -/
theorem ranker_serves_value (m : Libm Rat) (hm : IntPow m) (sign : String → Rat) (rules : Option (Nat → Rat))
    (bias : Option (List (HeadBias Rat))) (req : Request Rat) (ht : req.topic = false)
    (hr : ∀ r ∈ rules, ∀ a, r a = 0) (hn : (req.candidates.map (·.tweet_id)).Nodup)
    (hmu : ∀ c ∈ req.candidates, c.is_mutual_follow_author = true → c.in_network = true) :
    let pool := posts m (bias.getD []) req.candidates
    (rankPlain m (some published) sign rules bias req).2 =
      (dedup published req.candidates (pool.map fun p => some (value pool p))).map (·.getD 0) := by
  intro pool
  have id' (xs : List (Cand Rat)) : xs.map (recenter m []) = xs := by
    have : recenter m [] = id := rfl
    simp [this]
  have hv : (vmCompute m published sign rules bias req).scores = pool.map (value pool) := by
    have ex : published.exclude_ineligible = true := rfl
    unfold vmCompute
    simp only [published_weights, ht, published_context, ex, vm_inputs rules hr]
    have plain (h : bias = none ∨ (centeredInputs req.candidates).all (·.weighted_score.isSome) = true) :
        (valueScores m defaults { effective_oon_weight := 0.75 } (centeredInputs req.candidates)).scores =
          pool.map (value pool) := by
      have := stage_is_value m hm (bias.getD []) [] req.candidates ?_ hn hmu
      · rwa [id'] at this
      · rcases h with h | h
        · subst h; exact .inl rfl
        · right
          intro c hc
          simp only [centered_inputs_eq, List.all_map, List.all_eq_true] at h
          exact h c hc
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact plain (.inr h.1.2)
    · split
      · next h =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · exact plain (.inr h.2)
        · cases bias with
          | none => exact plain (.inl rfl)
          | some b => simp at h
      · next h =>
        cases bias with
        | none => simp at h
        | some b => exact stage_is_value m hm b b req.candidates (.inl rfl) hn hmu
  have on : (req.compute || published.compute) = true := by simp [published]
  have demo (cs : List (RankCand Rat)) (s : List (Option Rat)) : demote published cs s = s := rfl
  have crit (cs : List (RankCand Rat)) (s : List (Option Rat)) : critic m published cs s = s := by
    have : Arith.beq published.critic_weight (zero : Rat) = true := by decide +kernel
    simp only [critic, this, Bool.or_true, Bool.true_or, ite_true]
  simp only [rankPlain, on, ite_true, hv, demo, crit, List.map_map, rat_zero]
  rfl

/-! ## The reply covers every candidate -/

section Reply
variable {α : Type} [Arith α]
open Arith

theorem value_scores_length (m : Libm α) (w : Weights α) (ctx : Ctx α) (cs : List (Cand α)) :
    (valueScores m w ctx cs).scores.length = cs.length := by
  simp only [valueScores, valueScoresWith]
  split <;> simp only [cold_start_length, zip3, multipliers, List.length_zipWith, List.zip, List.length_map] <;>
    split <;> simp [authorPoolCounts]

/-- Published `rank`, without DPP, returns one score per candidate, for every
setting, input and libm. With `ranked_candidates`, the reply names every id. -/
theorem rank_answers_all (m : Libm α) (params : Option (VmParams α)) (sign : String → α)
    (rules : Option (Nat → α)) (bias : Option (List (HeadBias α))) (req : Request α) :
    (rankPlain m params sign rules bias req).2.length = req.candidates.length := by
  have inp (w : Weights α) (e : Bool) : (vmInputs w e rules req.candidates).length = req.candidates.length := by
    simp only [vmInputs]
    cases rules <;> simp only [List.length_map] <;> split <;> split <;>
      simp [setFutureCentered, setUserVideoContinuation]
  have vm (p : VmParams α) : (vmCompute m p sign rules bias req).scores.length = req.candidates.length := by
    unfold vmCompute
    simp only
    split
    · simp [value_scores_length, inp]
    · split
      · simp [value_scores_length, inp]
      · cases bias <;> simp [value_scores_length, inp]
  have dem (p : VmParams α) (s : List (Option α)) (h : s.length = req.candidates.length) :
      (demote p req.candidates s).length = req.candidates.length := by
    unfold demote; split <;> simp [h]
  have ded (p : VmParams α) (s : List (Option α)) : (dedup p req.candidates s).length = s.length := by
    unfold dedup; split <;> simp
  have cri (p : VmParams α) (s : List (Option α)) : (critic m p req.candidates s).length = s.length := by
    unfold critic
    simp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp
  cases params with
  | none => simp [rankPlain]
  | some p =>
    simp only [rankPlain, List.length_map, cri, ded]
    apply dem
    cases (req.compute || p.compute) <;> simp [vm]

omit [Arith α] in
theorem merge_complete (back : List (Served α)) (used : List Nat) (locals : List (Served α))
    (hn : (locals.map (·.tweet_id)).Nodup)
    (hu : ∀ x ∈ locals, x.tweet_id ∉ used)
    (h : ∀ x ∈ locals, ∃ r ∈ back, r.tweet_id = x.tweet_id) :
    ∀ y ∈ mergeServed used back locals, ∃ r ∈ back, r.tweet_id = y.tweet_id ∧ y.score = r.score := by
  induction locals generalizing used with
  | nil => simp [mergeServed]
  | cons x xs ih =>
    intro y hy
    simp only [mergeServed, List.mem_cons] at hy
    have hx : used.contains x.tweet_id = false := by
      simpa [List.contains_iff_mem] using hu x (by simp)
    rcases hy with hy | hy
    · obtain ⟨r, hr, he⟩ := h x (by simp)
      have : (back.reverse.find? (·.tweet_id == x.tweet_id)).isSome := by
        rw [List.find?_isSome]
        exact ⟨r, by simpa using hr, by simp [he]⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp this
      simp only [hx, Bool.false_eq_true, ite_false, hq] at hy
      refine ⟨q, by simpa using List.mem_of_find?_eq_some hq, ?_, ?_⟩
      · subst hy; simpa using List.find?_some hq
      · subst hy; rfl
    · simp only [List.map_cons, List.nodup_cons] at hn
      refine ih (x.tweet_id :: used) hn.2 ?_ (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy
      intro z hz hm
      rcases List.mem_cons.mp hm with e | e
      · exact hn.1 (e ▸ List.mem_map_of_mem hz)
      · exact hu z (List.mem_cons_of_mem _ hz) e

/-- `ranked_candidates`: the reply `vm-ranker` builds from its scores. -/
def reply (cs : List (RankCand α)) (scores : List α) : List (Served α) :=
  List.zipWith (fun c s => ⟨c.tweet_id, s, none⟩) cs scores

/-- With distinct ids, a reply built by the published service leaves no post
on its local score. The `missing_candidate` branch is then dead code. -/
theorem complete_reply_no_fallback (m : Libm α) (params : Option (VmParams α)) (sign : String → α)
    (rules : Option (Nat → α)) (bias : Option (List (HeadBias α))) (req : Request α) (locals : List (Served α))
    (hn : (req.candidates.map (·.tweet_id)).Nodup)
    (hl : locals.map (·.tweet_id) = req.candidates.map (·.tweet_id)) :
    let back := reply req.candidates (rankPlain m params sign rules bias req).2
    ∀ y ∈ finish (some back) locals, ∃ r ∈ back, r.tweet_id = y.tweet_id ∧ y.score = r.score := by
  intro back
  have ids : back.map (·.tweet_id) = req.candidates.map (·.tweet_id) := by
    have hlen := rank_answers_all m params sign rules bias req
    apply List.ext_getElem (by simp [back, reply, hlen])
    intro i h1 h2
    simp [back, reply]
  apply merge_complete back [] locals (hl ▸ hn) (by simp)
  intro x hx
  have : x.tweet_id ∈ back.map (·.tweet_id) := by
    rw [ids, ← hl]; exact List.mem_map_of_mem hx
  obtain ⟨r, hr, e⟩ := List.mem_map.mp this
  exact ⟨r, hr, e⟩

omit [Arith α] in
/-- Home Mixer's request leaves the viewer's following count at 0. The ranker
needs 5, so its new-user weight is unreachable from there at any age setting. -/
theorem home_requests_never_new_user (p : CtxParams α) (viewer : Nat) (now : Int) :
    newUser p viewer now 0 = false := by simp [newUser]

end Reply

/-! ## Which paths can carry the session-time term -/

theorem no_factors (c : Cand Rat) (s : Rat) :
    classFactorScore defaults { effective_oon_weight := 0.75 } c s = none := by
  unfold classFactorScore
  cases c.in_network with
  | none => simp
  | some b => cases b <;> simp

/-- With every score cached, the ranker returns the pre-debias scores. -/
theorem cached_page_scores (m : Libm Rat) (sign : String → Rat) (rules : Option (Nat → Rat))
    (hr : ∀ r ∈ rules, ∀ a, r a = 0) (bias : Option (List (HeadBias Rat))) (req : Request Rat)
    (ht : req.topic = false) (hc : ∀ c ∈ req.candidates, c.weighted_score.isSome) :
    (vmCompute m published sign rules bias req).scores =
      (valueScores m defaults { effective_oon_weight := 0.75 } (centeredInputs req.candidates)).scores := by
  have ex : published.exclude_ineligible = true := rfl
  have mu : defaults.multiplicative = false := rfl
  cases hcs : req.candidates with
  | nil =>
    apply List.ext_getElem?
    intro i
    have h0 : (valueScores m defaults { effective_oon_weight := 0.75 } (centeredInputs [])).scores = [] :=
      List.eq_nil_of_length_eq_zero (by rw [value_scores_length]; rfl)
    rw [h0]
    unfold vmCompute
    simp only [published_weights, ht, published_context, ex, vm_inputs rules hr, hcs]
    have h1 (xs : List (Cand Rat)) (h : xs = []) :
        (valueScores m defaults { effective_oon_weight := 0.75 } xs).scores = [] :=
      List.eq_nil_of_length_eq_zero (by rw [value_scores_length, h]; rfl)
    split
    · exact congrArg (·[i]?) h0
    · split
      · exact congrArg (·[i]?) h0
      · exact congrArg (·[i]?) (h1 _ (by cases bias <;> rfl))
  | cons c cs =>
    have all : (centeredInputs (c :: cs)).all (·.weighted_score.isSome) = true := by
      simp only [centered_inputs_eq, List.all_map, List.all_eq_true]
      intro d hd
      exact hc d (hcs ▸ hd)
    have ne : (centeredInputs (c :: cs)).isEmpty = false := by simp [centered_inputs_eq]
    unfold vmCompute
    simp only [published_weights, ht, published_context, ex, vm_inputs rules hr, hcs, mu, all, ne, Bool.not_false,
      Bool.and_true, Bool.true_and, Bool.true_or, ite_true]
    split <;> rfl

/-- A page whose posts all carry a cached score ignores every prediction sent
with it, including session time. The mean is computed and not used. -/
theorem cached_page_ignores_predictions (m : Libm Rat) (sign : String → Rat) (rules : Option (Nat → Rat))
    (hr : ∀ r ∈ rules, ∀ a, r a = 0) (bias : Option (List (HeadBias Rat))) (req : Request Rat)
    (ht : req.topic = false) (hc : ∀ c ∈ req.candidates, c.weighted_score.isSome)
    (f : RankCand Rat → Option (Scores Rat)) :
    let changed := req.candidates.map fun c => { c with phoenix_scores := f c }
    (vmCompute m published sign rules bias { req with candidates := changed }).scores =
      (vmCompute m published sign rules bias req).scores := by
  intro changed
  have cong (xs ys : List (Cand Rat))
      (h : xs.map (fun c => (baseWeighted m defaults c, c.author_id, c.author_exploration_bonus, oonApplies defaults c)) =
        ys.map (fun c => (baseWeighted m defaults c, c.author_id, c.author_exploration_bonus, oonApplies defaults c)))
      (hl : firstLift xs = firstLift ys) :
      (valueScores m defaults { effective_oon_weight := 0.75 } xs).scores =
        (valueScores m defaults { effective_oon_weight := 0.75 } ys).scores := by
    have len : xs.length = ys.length := by simpa using congrArg List.length h
    have pt (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length) := by
      have := congrArg (·[i]?) h
      simpa [h1, h2] using this
    have e1 : xs.map (baseWeighted m defaults) = ys.map (baseWeighted m defaults) :=
      List.ext_getElem (by simp [len]) fun i h1 h2 => by
        simp only [List.length_map] at h1 h2; simpa using (pt i h1 h2).1
    have e2 : xs.map (·.author_id) = ys.map (·.author_id) :=
      List.ext_getElem (by simp [len]) fun i h1 h2 => by
        simp only [List.length_map] at h1 h2; simpa using (pt i h1 h2).2.1
    have e3 (s : List Rat) : List.zipWith (fun s (c : Cand Rat) => addBonus s c.author_exploration_bonus defaults) s xs =
        List.zipWith (fun s (c : Cand Rat) => addBonus s c.author_exploration_bonus defaults) s ys :=
      List.ext_getElem (by simp [len]) fun i h1 h2 => by
        simp only [List.length_zipWith] at h1 h2
        simp [(pt i (by omega) (by omega)).2.2.1]
    have pre : defaults.multiplier_pre_offset = false := rfl
    have on : defaults.enable_author_diversity = true := rfl
    simp only [valueScores, valueScoresWith, pre, Bool.false_eq_true, ite_false, e1, e3, coldStart, hl, multipliers,
      on, ite_true, e2]
    apply List.ext_getElem (by simp [zip3, len])
    intro i h1 h2
    simp only [zip3, List.length_zipWith, List.zip] at h1 h2
    simp [zip3, List.zip, postOffset, no_factors, (pt i (by omega) (by omega)).2.2.2]
  rw [cached_page_scores m sign rules hr bias req ht hc,
    cached_page_scores m sign rules hr bias { req with candidates := changed } ht (by
      intro c h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact hc d hd)]
  apply cong
  · simp only [centered_inputs_eq, changed, List.map_map]
    apply List.map_congr_left
    intro c h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hc c h)
    simp only [Function.comp, Prod.mk.injEq]
    exact ⟨(cache_used _ _ _ s rfl hs).trans (cache_used _ _ _ s rfl hs).symm, rfl, rfl, rfl⟩
  · simp only [centered_inputs_eq, changed, firstLift, List.map_map, List.zipIdx_map, List.findSome?_map]
    rfl

/-- The local scorer never reads the session-time prediction, in either mode
and at any weights. -/
theorem local_ignores_session_time {α : Type} [Arith α] (m : Libm α) (w : Weights α) (big : Bool) (c : Post' α)
    (x : Option α) :
    localWeighted m w big { c with phoenix_scores := { c.phoenix_scores with home_future_time_5m_secs := x } } =
      localWeighted m w big c := rfl

/-! ## Closed form for a fresh page -/

/-- A page with fresh scores, one post per author, no cold-start lift and no
shared content. -/
structure Fresh (cs : List (RankCand Rat)) : Prop where
  ids : (cs.map (·.tweet_id)).Nodup
  authors : (cs.map (·.author_id)).Nodup
  uncached : ∀ c ∈ cs, c.weighted_score = none
  unlifted : ∀ c ∈ cs, c.cold_start_lift_to_rank = none
  follows : ∀ c ∈ cs, c.is_mutual_follow_author = true → c.in_network = true
  separate : cs.Pairwise fun a b => ¬ Collide true a b

/-- The additive sum without session time. -/
def plain (m : Libm Rat) (bias : List (HeadBias Rat)) (c : RankCand Rat) : Rat :=
  ForYou.raw (context c) (toHeads (effective m bias c) 0)

def served (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) (c : RankCand Rat) : Rat :=
  ForYou.offset (plain m bias c + 0.000225 * centered cs c) * network (context c)

theorem raw_split (k : Context) (s : Scores Rat) (z : Rat) :
    ForYou.raw k (toHeads s z) = ForYou.raw k (toHeads s 0) + 0.000225 * z := by
  simp only [toHeads, ForYou.raw, ForYou.interactions, ForYou.attention, ForYou.feedback, ForYou.other]
  grind

theorem earlier_alone (p : Post) (pool : List Post) (h : ∀ q ∈ pool, q.author = p.author → q.id = p.id) :
    earlier p pool = 0 := by
  unfold earlier
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq ha
  have h1 : (q.id != p.id) = true := by
    have := List.all_takeWhile (l := pool.mergeSort before) (p := fun x => x.id != p.id)
    exact List.all_eq_true.mp this q hq
  have h2 : q ∈ pool := (List.mergeSort_perm _ _).mem_iff.mp ((List.takeWhile_sublist _).subset hq)
  have := h q h2 (by simpa using ha)
  simp [this] at h1

theorem no_drops (cs : List (RankCand Rat)) (seen : Seen) (order : List Nat) (hn : order.Nodup)
    (hs : ∀ i ∈ order, ∀ c, cs[i]? = some c → hit true seen c = false)
    (hp : ∀ (i j : Nat) a b, i ≠ j → cs[i]? = some a → cs[j]? = some b → ¬ Collide true a b) :
    dropScan true cs seen order = [] := by
  induction order generalizing seen with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.nodup_cons] at hn
    simp only [dropScan]
    cases hc : cs[i]? with
    | none => exact ih seen hn.2 fun j hj => hs j (List.mem_cons_of_mem _ hj)
    | some c =>
      simp only [hs i (by simp) c hc, Bool.false_eq_true, ite_false]
      apply ih _ hn.2
      intro j hj d hd
      have old := hs j (List.mem_cons_of_mem _ hj) d hd
      have ne := hp i j c d (fun e => hn.1 (e ▸ hj)) hc hd
      simp only [hit, Bool.or_eq_false_iff, List.any_eq_false, List.contains_iff_mem] at old ⊢
      simp only [Collide, not_or, not_exists, not_and] at ne
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro x hx hm <;> rcases List.mem_append.mp hm with k | k
      · exact ne.1 x k hx
      · exact old.1.1 x hx k
      · exact ne.2.1 x k hx
      · exact old.1.2 x hx k
      · exact ne.2.2 x k hx
      · exact old.2 x hx k

theorem present_nodup (s : List (Option Rat)) : ((presentDesc s).map (·.1)).Nodup := by
  have hp : ((presentDesc s).map (·.1)).Perm
      ((s.zipIdx.filterMap fun (s, i) => s.map (i, ·)).map (·.1)) := (List.mergeSort_perm _ _).map _
  rw [hp.nodup_iff]
  have hs : ((s.zipIdx.filterMap fun (s, i) => s.map (i, ·)).map (·.1)).Sublist (s.zipIdx.map (·.2)) := by
    generalize s.zipIdx = z
    induction z with
    | nil => simp
    | cons a z ih =>
      obtain ⟨x, i⟩ := a
      cases x with
      | none => simpa using ih.cons i
      | some x => simpa using ih.cons_cons i
  apply List.Nodup.sublist hs
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem dedup_separate (cs : List (RankCand Rat)) (s : List (Option Rat))
    (h : cs.Pairwise fun a b => ¬ Collide true a b) : dedup published cs s = s := by
  have sym {a b : RankCand Rat} (h : Collide true a b) : Collide true b a := by
    rcases h with ⟨x, p, q⟩ | ⟨x, p, q⟩ | ⟨x, p, q⟩
    · exact .inl ⟨x, q, p⟩
    · exact .inr (.inl ⟨x, q, p⟩)
    · exact .inr (.inr ⟨x, q, p⟩)
  have hp (i j : Nat) (a b : RankCand Rat) (hne : i ≠ j) (ha : cs[i]? = some a) (hb : cs[j]? = some b) :
      ¬ Collide true a b := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    rcases Nat.lt_or_gt_of_ne hne with k | k
    · exact List.pairwise_iff_getElem.mp h i j hi hj k
    · exact fun c => List.pairwise_iff_getElem.mp h j i hj hi k (sym c)
  have e : published.dedup_enabled = true := rfl
  have f : published.dedup_md5 = true := rfl
  simp only [dedup, e, f, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [no_drops cs {} _ (present_nodup _) (by intro i _ c _; simp [hit]) hp]
  simp

/-- On such a page the published ranker serves exactly `served`. -/
theorem fresh_scores (m : Libm Rat) (hm : IntPow m) (sign : String → Rat) (rules : Option (Nat → Rat))
    (bias : Option (List (HeadBias Rat))) (req : Request Rat) (ht : req.topic = false)
    (hr : ∀ r ∈ rules, ∀ a, r a = 0) (h : Fresh req.candidates) :
    (rankPlain m (some published) sign rules bias req).2 =
      req.candidates.map (served m (bias.getD []) req.candidates) := by
  rw [ranker_serves_value m hm sign rules bias req ht hr h.ids h.follows, dedup_separate _ _ h.separate]
  generalize bias.getD [] = b
  generalize req.candidates = cs at h
  have nolift : firstRank cs = none := by
    simp only [firstRank, List.findSome?_eq_none_iff]
    rintro ⟨c, i⟩ hc
    simp [h.unlifted c (List.fst_mem_of_mem_zipIdx hc)]
  simp only [List.map_map]
  apply List.ext_getElem (by simp [posts])
  intro i h1 h2
  simp only [List.length_map] at h2
  have hp : (posts m b cs)[i]'(by simpa [posts] using h2) = toPost m b cs cs[i] none := by
    simp [posts, nolift, targetOf]
  simp only [List.getElem_map, Function.comp, Option.getD_some, hp]
  have he : earlier (toPost m b cs cs[i] none) (posts m b cs) = 0 := by
    apply earlier_alone
    intro q hq ha
    simp only [posts, List.mem_map] at hq
    obtain ⟨⟨c, j⟩, hj, rfl⟩ := hq
    have hj' := List.mk_mem_zipIdx_iff_getElem?.mp hj
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hj'
    have : j = i := (h.authors.getElem_inj (i := j) (j := i) (hi := by simpa using hl) (hj := by simpa using h2)).mp
      (by simpa [toPost] using ha)
    subst this; rfl
  have hu := h.uncached cs[i] (List.getElem_mem h2)
  unfold value
  rw [he]
  simp only [adjusted, first_three.1, strength, toPost, lift, Option.elim_none, ForYou.base, hu,
    Option.getD_none, raw_split _ _ (centered cs cs[i]), served, plain, Rat.mul_one]

/-! ## When a change elsewhere reverses two posts -/

/-- The score of a fresh post whose session prediction is `x`, given the mean. -/
def scoreAt (m : Libm Rat) (bias : List (HeadBias Rat)) (c : RankCand Rat) (x mean : Rat) : Rat :=
  ForYou.offset (plain m bias c + 0.000225 * (x - mean)) * network (context c)

theorem served_at (m : Libm Rat) (bias : List (HeadBias Rat)) (cs : List (RankCand Rat)) (c : RankCand Rat)
    {x mean : Rat} (hx : sessionSecs c = some x) (hm : sessionMean cs = some mean) :
    served m bias cs c = scoreAt m bias c x mean := by
  simp [served, scoreAt, centered, hx, hm]

theorem network_cases (k : Context) : network k = 1 ∨ network k = 0.75 := by
  unfold network; split <;> simp

/-- An in-network post that is neither a reply nor a repost keeps its score. -/
theorem network_full (k : Context) : network k = 1 ↔ k.follows = true ∧ k.reply = false ∧ k.repost = false := by
  obtain ⟨a, b, c, d⟩ := k
  cases a <;> cases c <;> cases d <;> simp [network] <;> decide +kernel

/-- Posts with the same network factor never swap when only the mean moves. -/
theorem same_network_keeps_order (m : Libm Rat) (bias : List (HeadBias Rat)) (c d : RankCand Rat) (x y m1 m2 : Rat)
    (hn : network (context c) = network (context d)) :
    scoreAt m bias c x m1 < scoreAt m bias d y m1 ↔ scoreAt m bias c x m2 < scoreAt m bias d y m2 := by
  have pos : 0 < network (context d) := by rcases network_cases (context d) with h | h <;> rw [h] <;> decide +kernel
  have key (t : Rat) : scoreAt m bias c x t < scoreAt m bias d y t ↔
      plain m bias c + 0.000225 * x < plain m bias d + 0.000225 * y := by
    unfold scoreAt
    rw [hn, Rat.mul_lt_mul_right pos]
    constructor
    · intro h
      have back := ForYou.offset_order (plain m bias d + 0.000225 * (y - t)) (plain m bias c + 0.000225 * (x - t))
      by_cases k : plain m bias c + 0.000225 * (x - t) = plain m bias d + 0.000225 * (y - t)
      · rw [k] at h; grind
      · grind
    · intro h
      exact ForYou.offset_order _ _ (by grind)
  rw [key, key]

/-- **Exact reversal condition.** While both additive totals stay nonnegative,
`c` leads `d` at mean `m1` and trails at `m2` exactly when its lead is positive
and smaller than 0.000225 × (difference in network factor) × (mean shift). -/
theorem reversal_iff (m : Libm Rat) (bias : List (HeadBias Rat)) (c d : RankCand Rat) (x y m1 m2 : Rat)
    (c1 : 0 ≤ plain m bias c + 0.000225 * (x - m1)) (c2 : 0 ≤ plain m bias c + 0.000225 * (x - m2))
    (d1 : 0 ≤ plain m bias d + 0.000225 * (y - m1)) (d2 : 0 ≤ plain m bias d + 0.000225 * (y - m2)) :
    (scoreAt m bias d y m1 < scoreAt m bias c x m1 ∧ scoreAt m bias c x m2 < scoreAt m bias d y m2) ↔
      0 < scoreAt m bias c x m1 - scoreAt m bias d y m1 ∧
        scoreAt m bias c x m1 - scoreAt m bias d y m1 <
          0.000225 * (network (context c) - network (context d)) * (m2 - m1) := by
  have pos {z : Rat} (h : 0 ≤ z) : ForYou.offset z = z + 0.001 := by
    unfold ForYou.offset; rw [ite_eq_right (by grind)]
  unfold scoreAt
  rw [pos c1, pos c2, pos d1, pos d2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> grind

/-- When the mean rises, the only post that can lose a lead this way is an
in-network original, and it loses it to a discounted post. The lead was under
0.00005625 per second of shift. -/
theorem reversal_shape (m : Libm Rat) (bias : List (HeadBias Rat)) (c d : RankCand Rat) (x y m1 m2 : Rat)
    (up : m1 < m2)
    (c1 : 0 ≤ plain m bias c + 0.000225 * (x - m1)) (c2 : 0 ≤ plain m bias c + 0.000225 * (x - m2))
    (d1 : 0 ≤ plain m bias d + 0.000225 * (y - m1)) (d2 : 0 ≤ plain m bias d + 0.000225 * (y - m2))
    (lead : scoreAt m bias d y m1 < scoreAt m bias c x m1) (lost : scoreAt m bias c x m2 < scoreAt m bias d y m2) :
    network (context c) = 1 ∧ network (context d) = 0.75 ∧
      scoreAt m bias c x m1 - scoreAt m bias d y m1 < 0.00005625 * (m2 - m1) := by
  have ⟨h1, h2⟩ := (reversal_iff m bias c d x y m1 m2 c1 c2 d1 d2).mp ⟨lead, lost⟩
  rcases network_cases (context c) with hc | hc <;> rcases network_cases (context d) with hd | hd <;>
    rw [hc, hd] at h2 <;> refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ### How far one post moves the mean -/

theorem mean_of_split (l r : List (RankCand Rat)) (t : RankCand Rat) {x : Rat} (hx : sessionSecs t = some x) :
    let known := (l ++ r).filterMap sessionSecs
    sessionMean (l ++ t :: r) = some ((known.sum + x) / (((known.length + 1 : Nat) : Int) : Rat)) := by
  intro known
  have fold (xs : List Rat) (a : Rat) : xs.foldl (· + ·) a = a + xs.sum := by
    induction xs generalizing a with
    | nil => simp [Rat.add_zero]
    | cons y ys ih => simp [ih, Rat.add_assoc]
  have hk : known = l.filterMap sessionSecs ++ r.filterMap sessionSecs := by simp [known]
  simp only [sessionMean, List.filterMap_append, List.filterMap_cons, hx, fold, hk, List.sum_append, List.sum_cons,
    List.length_append, List.length_cons]
  rw [ite_eq_left (by omega)]
  congr 2
  grind

/-- Changing one prediction from `x` to `y` moves the mean by `(y - x) / n`,
where `n` counts the posts that have a prediction. -/
theorem replace_shifts_mean (l r : List (RankCand Rat)) (t t' : RankCand Rat) {x y : Rat}
    (hx : sessionSecs t = some x) (hy : sessionSecs t' = some y) :
    ∃ a b, sessionMean (l ++ t :: r) = some a ∧ sessionMean (l ++ t' :: r) = some b ∧
      b - a = (y - x) / (((((l ++ r).filterMap sessionSecs).length + 1 : Nat) : Int) : Rat) := by
  refine ⟨_, _, mean_of_split l r t hx, mean_of_split l r t' hy, ?_⟩
  simp only [Rat.div_def]
  grind

/-- Adding a post with prediction `x` to a pool with mean `a` over `n`
predictions moves the mean by `(x - a) / (n + 1)`. -/
theorem insert_shifts_mean (l r : List (RankCand Rat)) (t : RankCand Rat) {x a : Rat}
    (hx : sessionSecs t = some x) (ha : sessionMean (l ++ r) = some a) :
    ∃ b, sessionMean (l ++ t :: r) = some b ∧
      b - a = (x - a) / (((((l ++ r).filterMap sessionSecs).length + 1 : Nat) : Int) : Rat) := by
  refine ⟨_, mean_of_split l r t hx, ?_⟩
  have fold (xs : List Rat) (a : Rat) : xs.foldl (· + ·) a = a + xs.sum := by
    induction xs generalizing a with
    | nil => simp [Rat.add_zero]
    | cons y ys ih => simp [ih, Rat.add_assoc]
  unfold sessionMean at ha
  generalize (l ++ r).filterMap sessionSecs = k at ha ⊢
  simp only [fold, Rat.zero_add] at ha
  split at ha
  · next h =>
    cases ha
    have p1 : (0 : Rat) < ((k.length : Int) : Rat) := by exact_mod_cast h
    have e : (((k.length + 1 : Nat) : Int) : Rat) = ((k.length : Int) : Rat) + 1 := by push_cast; rfl
    rw [e]
    generalize ((k.length : Int) : Rat) = n at p1 ⊢
    have n0 : n ≠ 0 := by grind
    have n1 : n + 1 ≠ 0 := by grind
    simp only [Rat.div_def]
    have := Rat.mul_inv_cancel _ n0
    have := Rat.mul_inv_cancel _ n1
    grind
  · cases ha

/-- **Exact condition for a third post to reverse two others**, on the scores
the published ranker serves. `t` and `t'` are the third post before and after.
`n` counts the posts with a session prediction. -/
theorem third_post_reverses_iff (m : Libm Rat) (bias : List (HeadBias Rat)) (l r : List (RankCand Rat))
    (t t' c d : RankCand Rat) {x y u v : Rat} (hx : sessionSecs t = some x) (hy : sessionSecs t' = some y)
    (hc : sessionSecs c = some u) (hd : sessionSecs d = some v)
    (c1 : 0 ≤ plain m bias c + 0.000225 * centered (l ++ t :: r) c)
    (c2 : 0 ≤ plain m bias c + 0.000225 * centered (l ++ t' :: r) c)
    (d1 : 0 ≤ plain m bias d + 0.000225 * centered (l ++ t :: r) d)
    (d2 : 0 ≤ plain m bias d + 0.000225 * centered (l ++ t' :: r) d) :
    let n : Rat := (((((l ++ r).filterMap sessionSecs).length + 1 : Nat) : Int) : Rat)
    let gap := served m bias (l ++ t :: r) c - served m bias (l ++ t :: r) d
    (served m bias (l ++ t :: r) d < served m bias (l ++ t :: r) c ∧
        served m bias (l ++ t' :: r) c < served m bias (l ++ t' :: r) d) ↔
      0 < gap ∧ gap < 0.000225 * (network (context c) - network (context d)) * ((y - x) / n) := by
  intro n gap
  obtain ⟨a, b, ha, hb, hs⟩ := replace_shifts_mean l r t t' hx hy
  simp only [centered, hc, hd, ha, hb] at c1 c2 d1 d2
  simp only [gap, served_at m bias _ c hc ha, served_at m bias _ c hc hb, served_at m bias _ d hd ha,
    served_at m bias _ d hd hb, n, ← hs]
  exact reversal_iff m bias c d u v a b c1 c2 d1 d2

/-! ## Through Home Mixer -/

/-- The merge gives every post the ranker's score, in request order. -/
theorem finish_reply (cs : List (RankCand Rat)) (scores : List Rat) (locals : List (Served Rat))
    (len : scores.length = cs.length) (hn : (cs.map (·.tweet_id)).Nodup)
    (hl : locals.map (·.tweet_id) = cs.map (·.tweet_id)) :
    (finish (some (reply cs scores)) locals).map (·.score) = scores := by
  have ids : (reply cs scores).map (·.tweet_id) = cs.map (·.tweet_id) := by
    apply List.ext_getElem (by simp [reply, len])
    intro i h1 h2
    simp [reply]
  have mids (used : List Nat) (back xs : List (Served Rat)) :
      (mergeServed used back xs).map (·.tweet_id) = xs.map (·.tweet_id) := by
    induction xs generalizing used with
    | nil => rfl
    | cons x xs ih =>
      simp only [mergeServed, List.map_cons, ih, List.cons.injEq, and_true]
      split <;> rfl
  have fin : (finish (some (reply cs scores)) locals).map (·.tweet_id) = cs.map (·.tweet_id) := by
    simp only [finish, mids, hl]
  have flen : (finish (some (reply cs scores)) locals).length = cs.length := by
    simpa using congrArg List.length fin
  have key := merge_complete (reply cs scores) [] locals (hl ▸ hn) (by simp) (by
    intro x hx
    have : x.tweet_id ∈ (reply cs scores).map (·.tweet_id) := by
      rw [ids, ← hl]; exact List.mem_map_of_mem hx
    obtain ⟨r, hr, e⟩ := List.mem_map.mp this
    exact ⟨r, hr, e⟩)
  apply List.ext_getElem (by simp [flen, len])
  intro i h1 h2
  simp only [List.length_map] at h1
  have hi : i < cs.length := flen ▸ h1
  obtain ⟨r, hr, e, s⟩ := key _ (List.getElem_mem h1)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hj' : j < cs.length := by simpa [reply, len] using hj
  have a : (reply cs scores)[j].tweet_id = cs[j].tweet_id := by simp [reply]
  have b : (finish (some (reply cs scores)) locals)[i].tweet_id = cs[i].tweet_id := by
    have := congrArg (·[i]?) fin
    simpa [h1, hi] using this
  have : j = i := (hn.getElem_inj (i := j) (j := i) (hi := by simpa using hj') (hj := by simpa using hi)).mp (by
    simp only [List.getElem_map]; rw [← a, ← b]; exact e)
  subst this
  simp only [List.getElem_map]
  exact s.trans (by simp [reply])

/-- One default Home Mixer scoring pass on a fresh page: request building, the
published ranker, and the merge into locally scored posts. `local'` is whatever
the local scorer produced. No cold-start lift was drawn. -/
def homeScores (m : Libm Rat) (sign : String → Rat) (rules : Option (Nat → Rat))
    (bias : Option (List (HeadBias Rat))) (local' : Post' Rat → Rat) (cs : List (Post' Rat)) : List Rat :=
  let sent := cs.map fun c => toRank false (local' c) none c
  let answer := reply sent (rankPlain m (some published) sign rules bias { candidates := sent }).2
  (finish (some answer) (cs.map fun c => ⟨c.tweet_id, local' c, none⟩)).map (·.score)

theorem home_scores (m : Libm Rat) (hm : IntPow m) (sign : String → Rat) (rules : Option (Nat → Rat))
    (hr : ∀ r ∈ rules, ∀ a, r a = 0) (bias : Option (List (HeadBias Rat))) (local' : Post' Rat → Rat)
    (cs : List (Post' Rat)) (h : Fresh (cs.map fun c => toRank false (local' c) none c)) :
    let sent := cs.map fun c => toRank false (local' c) none c
    homeScores m sign rules bias local' cs = sent.map (served m (bias.getD []) sent) := by
  intro sent
  simp only [homeScores]
  rw [finish_reply _ _ _ (by rw [rank_answers_all]) h.ids (by simp [toRank, Function.comp_def])]
  exact fresh_scores m hm sign rules bias { candidates := sent } rfl hr h

/-! ### An example at ordinary magnitudes

Every probability is small, and session predictions stay within 150 seconds of
the request average. The third post changes from -150 to 150 seconds. -/

/-- An in-network original. -/
def ownPost : Post' Rat where
  tweet_id := 1
  author_id := 1
  in_network := some true
  phoenix_scores := {
    favorite_score := some 0.06, reply_score := some 0.004, retweet_score := some 0.006, share_score := some 0.002
    click_score := some 0.05, dwell_score := some 0.5, dwell_time := some 8, not_interested_score := some 0.0005
    report_score := some 0.00001, not_dwelled_score := some 0.4, home_future_time_5m_secs := some 0 }

/-- An out-of-network post with a stronger prediction. -/
def foundPost : Post' Rat where
  tweet_id := 2
  author_id := 2
  in_network := some false
  phoenix_scores := {
    favorite_score := some 0.08, reply_score := some 0.005, retweet_score := some 0.01821, share_score := some 0.003
    click_score := some 0.06, dwell_score := some 0.5, dwell_time := some 9, not_interested_score := some 0.0005
    report_score := some 0.00001, not_dwelled_score := some 0.4, home_future_time_5m_secs := some 0 }

/-- A weak post. `secs` is its predicted session time. -/
def weakPost (id : Nat) (secs : Rat) : Post' Rat where
  tweet_id := id
  author_id := id
  in_network := some true
  phoenix_scores := {
    favorite_score := some 0.02, retweet_score := some 0.001, click_score := some 0.02, dwell_score := some 0.3
    dwell_time := some 4, not_interested_score := some 0.0005, not_dwelled_score := some 0.6
    home_future_time_5m_secs := some secs }

/-- The two posts, a third weak one, and `n` more. -/
def page (n : Nat) (secs : Rat) : List (Post' Rat) :=
  ownPost :: foundPost :: weakPost 3 secs :: (List.range n).map fun k => weakPost (k + 4) 0

def ranked (local' : Post' Rat → Rat) (c : Post' Rat) : RankCand Rat := toRank false (local' c) none c

theorem page_ids (local' : Post' Rat → Rat) (n : Nat) (secs : Rat) :
    ((page n secs).map (ranked local')).map (·.tweet_id) = 1 :: 2 :: 3 :: (List.range n).map (· + 4) := by
  simp [page, ranked, toRank, ownPost, foundPost, weakPost, Function.comp_def]

theorem page_fresh (local' : Post' Rat → Rat) (n : Nat) (secs : Rat) : Fresh ((page n secs).map (ranked local')) := by
  have nd : ((page n secs).map (ranked local') |>.map (·.tweet_id)).Nodup := by
    rw [page_ids]
    simp only [List.nodup_cons, List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]
    refine ⟨⟨by omega, by omega, fun x _ => by omega⟩, ⟨by omega, fun x _ => by omega⟩, fun x _ => by omega, ?_⟩
    exact List.Pairwise.map _ (fun a b h => by omega) List.nodup_range
  have each (P : RankCand Rat → Prop) (h1 : P (ranked local' ownPost)) (h2 : P (ranked local' foundPost))
      (h3 : ∀ k s, P (ranked local' (weakPost k s))) : ∀ c ∈ (page n secs).map (ranked local'), P c := by
    intro c hc
    simp only [page, List.map_cons, List.mem_cons, List.map_map, List.mem_map] at hc
    rcases hc with rfl | rfl | rfl | ⟨k, _, rfl⟩
    · exact h1
    · exact h2
    · exact h3 _ _
    · exact h3 _ _
  have bare : ∀ c ∈ (page n secs).map (ranked local'),
      postIds c = [c.tweet_id] ∨ postIds c = [] := each _ (.inl rfl) (.inl rfl) (by
        intro k s; simp [postIds, ranked, toRank, weakPost]; omega)
  have media : ∀ c ∈ (page n secs).map (ranked local'), mediaIds c = [] ∧ hashes true c = [] :=
    each _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun _ _ => ⟨rfl, rfl⟩
  refine ⟨nd, ?_, each _ rfl rfl fun _ _ => rfl, each _ rfl rfl fun _ _ => rfl,
    each _ (fun h => rfl) (fun h => by simp [ranked, toRank, foundPost] at h) (fun _ _ _ => rfl), ?_⟩
  · have : ((page n secs).map (ranked local')).map (·.author_id) = ((page n secs).map (ranked local')).map (·.tweet_id) :=
      List.map_congr_left (each _ rfl rfl fun _ _ => rfl)
    rw [this]; exact nd
  · have pw := List.pairwise_map.mp nd
    refine pw.imp_of_mem ?_
    intro a b ha hb hne h
    rcases h with ⟨x, p, q⟩ | ⟨x, p, _⟩ | ⟨x, p, _⟩
    · rcases bare a ha with e | e <;> rcases bare b hb with f | f <;> rw [e] at p <;> rw [f] at q <;> simp_all
    · rw [(media a ha).1] at p; cases p
    · rw [(media a ha).2] at p; cases p

theorem page_mean (local' : Post' Rat → Rat) (n : Nat) (secs : Rat) :
    sessionMean ((page n secs).map (ranked local')) = some (secs / (((n + 3 : Nat) : Int) : Rat)) := by
  have split : (page n secs).map (ranked local') = [ranked local' ownPost, ranked local' foundPost] ++
      ranked local' (weakPost 3 secs) :: ((List.range n).map fun k => weakPost (k + 4) 0).map (ranked local') := rfl
  have zeros (xs : List Nat) : (((xs.map fun k => weakPost (k + 4) 0).map (ranked local')).filterMap sessionSecs) =
      List.replicate xs.length 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, ← ih]
      rfl
  have sum (k : Nat) : (List.replicate k (0 : Rat)).sum = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih, Rat.add_zero]
  rw [split, mean_of_split _ _ _ (show sessionSecs (ranked local' (weakPost 3 secs)) = some secs from rfl)]
  have h2 : ([ranked local' ownPost, ranked local' foundPost]).filterMap sessionSecs = [0, 0] := rfl
  simp only [List.filterMap_append, zeros, h2, List.length_range, List.sum_append, sum, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  congr 2
  · simp [Rat.add_zero, Rat.zero_add]
  · congr 2; omega

theorem page_plain (m : Libm Rat) (local' : Post' Rat → Rat) :
    plain m [] (ranked local' ownPost) = 0.130176 ∧ plain m [] (ranked local' foundPost) = 0.173904 ∧
      ∀ k s, plain m [] (ranked local' (weakPost k s)) = 0.02274 := by
  refine ⟨?_, ?_, fun k s => ?_⟩
  · show ForYou.raw { follows := true } (toHeads ownPost.phoenix_scores 0) = _
    decide +kernel
  · show ForYou.raw { follows := false } (toHeads foundPost.phoenix_scores 0) = _
    decide +kernel
  · show ForYou.raw { follows := true } (toHeads (weakPost 0 0).phoenix_scores 0) = _
    decide +kernel

/-- **The reversal at ordinary magnitudes, for every pool of 3 to 1,500
posts.** Home Mixer's scores for the first two posts swap when only the weak
third post's session prediction changes, from -150 to 150. The first two always
score above all others, so neither the third post nor any other wins. -/
theorem weak_post_reverses_top_two (m : Libm Rat) (hm : IntPow m) (sign : String → Rat)
    (rules : Option (Nat → Rat)) (hr : ∀ r ∈ rules, ∀ a, r a = 0) (local' : Post' Rat → Rat)
    (n : Nat) (hn : n ≤ 1497) :
    (∃ a b rest, homeScores m sign rules none local' (page n (-150)) = a :: b :: rest ∧
        b < a ∧ ∀ s ∈ rest, s < b) ∧
      ∃ a b rest, homeScores m sign rules none local' (page n 150) = a :: b :: rest ∧
        a < b ∧ ∀ s ∈ rest, s < a := by
  obtain ⟨pa, pb, pc⟩ := page_plain m local'
  have score (secs : Rat) : homeScores m sign rules none local' (page n secs) =
      (page n secs).map fun c => served m [] ((page n secs).map (ranked local')) (ranked local' c) := by
    have := home_scores m hm sign rules hr none local' (page n secs) (page_fresh local' n secs)
    simp only [List.map_map] at this
    exact this
  have at' (secs x : Rat) (c : Post' Rat) (hx : sessionSecs (ranked local' c) = some x) :=
    served_at m [] _ (ranked local' c) hx (page_mean local' n secs)
  have na : network (context (ranked local' ownPost)) = 1 := rfl
  have nb : network (context (ranked local' foundPost)) = 0.75 := rfl
  have nc (k : Nat) (s : Rat) : network (context (ranked local' (weakPost k s))) = 1 := rfl
  have inv : 0.0006 < (((n + 3 : Nat) : Int) : Rat)⁻¹ ∧ (((n + 3 : Nat) : Int) : Rat)⁻¹ ≤ 1 / 3 := by
    have h1 : (3 : Rat) ≤ (((n + 3 : Nat) : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (by omega : (3 : Int) ≤ ((n + 3 : Nat) : Int))
    have h2 : (((n + 3 : Nat) : Int) : Rat) ≤ 1500 :=
      Rat.intCast_le_intCast.mpr (by omega : ((n + 3 : Nat) : Int) ≤ (1500 : Int))
    generalize (((n + 3 : Nat) : Int) : Rat) = q at h1 h2
    have hq : 0 < q := by grind
    have hi := Rat.inv_pos.mpr hq
    have e := Rat.mul_inv_cancel q (by grind)
    have u1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hi)
    have u2 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hi)
    constructor <;> grind
  have rest (secs lo : Rat) (h : ∀ k s, (s = secs ∨ s = 0) →
      served m [] ((page n secs).map (ranked local')) (ranked local' (weakPost k s)) < lo) :
      ∀ s ∈ (weakPost 3 secs :: (List.range n).map fun k => weakPost (k + 4) 0).map
        (fun c => served m [] ((page n secs).map (ranked local')) (ranked local' c)), s < lo := by
    intro s hs
    simp only [List.map_cons, List.mem_cons, List.map_map, List.mem_map] at hs
    rcases hs with rfl | ⟨k, _, rfl⟩
    · exact h _ _ (.inl rfl)
    · exact h _ _ (.inr rfl)
  have eval (secs : Rat) := And.intro (at' secs 0 ownPost rfl) (And.intro (at' secs 0 foundPost rfl)
    fun k s => at' secs s (weakPost k s) rfl)
  simp only [scoreAt, pa, pb, pc, na, nb, nc, Rat.div_def] at eval
  generalize (((n + 3 : Nat) : Int) : Rat)⁻¹ = q at inv eval
  obtain ⟨q1, q2⟩ := inv
  refine ⟨⟨_, _, _, score (-150), ?_, rest (-150) _ ?_⟩, ⟨_, _, _, score 150, ?_, rest 150 _ ?_⟩⟩
  · dsimp only
    rw [(eval (-150)).1, (eval (-150)).2.1]
    unfold ForYou.offset; split <;> split <;> grind
  · intro k s hs
    dsimp only
    rw [(eval (-150)).2.1, (eval (-150)).2.2]
    unfold ForYou.offset; rcases hs with rfl | rfl <;> split <;> split <;> grind
  · dsimp only
    rw [(eval 150).1, (eval 150).2.1]
    unfold ForYou.offset; split <;> split <;> grind
  · intro k s hs
    dsimp only
    rw [(eval 150).1, (eval 150).2.2]
    unfold ForYou.offset; rcases hs with rfl | rfl <;> split <;> split <;> grind

/-- The original three-post example, on the scores of a full default pass. The
two posts swap and the third never wins. Its retweet probabilities, 0.5 and
0.66, are far above ordinary ones. -/
theorem original_example_full_pass (m : Libm Rat) (hm : IntPow m) (sign : String → Rat) (local' : Post' Rat → Rat) :
    let a : Post' Rat := {
      tweet_id := 1
      author_id := 1
      in_network := some true
      phoenix_scores := { retweet_score := some 0.5, home_future_time_5m_secs := some 0 } }
    let b : Post' Rat := {
      tweet_id := 2
      author_id := 2
      in_network := some false
      phoenix_scores := { retweet_score := some 0.66, home_future_time_5m_secs := some 0 } }
    let third (secs : Rat) : Post' Rat := {
      tweet_id := 3
      author_id := 3
      in_network := some true
      phoenix_scores := { home_future_time_5m_secs := some secs } }
    homeScores m sign none none local' [a, b, third 0] = [0.501, 0.49575, 0.001] ∧
      homeScores m sign none none local' [a, b, third 300] = [0.4785, 0.478875, 0.046] := by
  intro a b third
  have go (secs : Rat) : homeScores m sign none none local' [a, b, third secs] =
      ([a, b, third secs].map (ranked local')).map (served m [] ([a, b, third secs].map (ranked local'))) := by
    refine home_scores m hm sign none (by simp) none local' [a, b, third secs]
      ⟨by simp [toRank, a, b, third], by simp [toRank, a, b, third], ?_, ?_, ?_, ?_⟩
    · simp [toRank, a, b, third]
    · simp [toRank]
    · simp [toRank, a, b, third]
    · simp [Collide, toRank, a, b, third, postIds, mediaIds, hashes]
  have sums (secs : Rat) : sessionMean ([a, b, third secs].map (ranked local')) = some (secs / 3) := by
    show some ((0 + 0 + 0 + secs) / _) = _
    simp only [Rat.zero_add]
    rfl
  have pa : plain m [] (ranked local' a) = 0.5 := by
    show ForYou.raw { follows := true } (toHeads { retweet_score := some 0.5 } 0) = _
    decide +kernel
  have pb : plain m [] (ranked local' b) = 0.66 := by
    show ForYou.raw { follows := false } (toHeads { retweet_score := some 0.66 } 0) = _
    decide +kernel
  have pc (s : Rat) : plain m [] (ranked local' (third s)) = 0 := by
    show ForYou.raw { follows := true } (toHeads {} 0) = _
    decide +kernel
  have na : network (context (ranked local' a)) = 1 := rfl
  have nb : network (context (ranked local' b)) = 0.75 := rfl
  have nc (s : Rat) : network (context (ranked local' (third s))) = 1 := rfl
  have eval (secs : Rat) := And.intro (served_at m [] _ (ranked local' a) (x := 0) rfl (sums secs))
    (And.intro (served_at m [] _ (ranked local' b) (x := 0) rfl (sums secs))
      (served_at m [] _ (ranked local' (third secs)) (x := secs) rfl (sums secs)))
  simp only [scoreAt, pa, pb, pc, na, nb, nc] at eval
  rw [go, go]
  simp only [List.map_cons, List.map_nil] at eval ⊢
  rw [(eval 0).1, (eval 0).2.1, (eval 0).2.2, (eval 300).1, (eval 300).2.1, (eval 300).2.2]
  decide +kernel

end ForYou.ScoreComposition
