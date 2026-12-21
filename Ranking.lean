import Std

/-!
A mathematical model of selected For You rules at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122. Exact rationals, ordinary
weighted VM defaults. See README.md for the source map and limitations.
-/
namespace ForYou
set_option maxHeartbeats 1000000

-- Phoenix README. Non-padding candidate query at index i ≥ start.
def visibleKey (start i j : Nat) : Bool := j < start || i == j

theorem isolated (start i j : Nat) (_hi : start ≤ i) (hj : start ≤ j) (hne : i ≠ j) :
    visibleKey start i j = false := by simp [visibleKey, Nat.not_lt.mpr hj, hne]

-- The two-candidate cutoff for the dot-product retrieval rule.
def dot (u p : List Rat) : Rat := (List.zipWith (· * ·) u p).sum

theorem audience_reversal :
    dot [1,0] [1,0] > dot [1,0] [0,1] ∧
    dot [0,1] [1,0] < dot [0,1] [0,1] := by simp [dot]; grind

structure Context where
  follows : Bool := true
  followsBack : Bool := false
  reply : Bool := false
  repost : Bool := false
  deriving Repr

def original (c : Context) := !c.reply && !c.repost

-- Known network status. This models OONRetweetReplyFilter alone.
def passesKind (c : Context) (ancestors allow phoenix rootOnly toRoot : Bool) : Bool :=
  let dropped := c.reply && !(allow && phoenix && (!rootOnly || toRoot))
  !((!c.follows && (c.repost || dropped)) || (c.reply && !ancestors))

theorem discovery_default (c : Context) (h : c.follows = false) (a p r t : Bool) :
    passesKind c a false p r t = original c := by
  simp [passesKind, original, h]
  grind

theorem missing_ancestors (c : Context) (h : c.reply = true) (e p r t : Bool) :
    passesKind c false e p r t = false := by simp [passesKind, h]

theorem reply_exception :
    passesKind {follows := false, reply := true} true true true true true = true := by rfl

structure Heads where
  favorite : Rat := 0
  reply : Rat := 0
  retweet : Rat := 0
  photo_expand : Rat := 0
  video_open : Rat := 0
  click : Rat := 0
  open_link : Rat := 0
  profile_click : Rat := 0
  vqv : Rat := 0
  share : Rat := 0
  share_via_dm : Rat := 0
  share_via_copy_link : Rat := 0
  dwell : Rat := 0
  quote : Rat := 0
  quoted_click : Rat := 0
  quoted_vqv : Rat := 0
  dwell_time : Rat := 0
  click_dwell_time : Rat := 0
  home_video_continuation_secs : Rat := 0
  user_video_continuation_secs : Rat := 0
  home_profile_visit_secs : Rat := 0
  follow_author : Rat := 0
  not_interested : Rat := 0
  block_author : Rat := 0
  mute_author : Rat := 0
  report : Rat := 0
  not_dwelled : Rat := 0
  post_unexplored : Rat := 0
  post_video : Rat := 0
  grok_analyze : Rat := 0
  future_time_5m_centered_secs : Rat := 0
  completion : Rat := 0

-- Inputs are effective predictions. Missing values contribute zero.
def mask (p : Heads) (noReply noShare noClick : Bool) : Heads :=
  { p with
    reply := if noReply then 0 else p.reply
    share := if noShare then 0 else p.share
    share_via_dm := if noShare then 0 else p.share_via_dm
    share_via_copy_link := if noShare then 0 else p.share_via_copy_link
    click := if noClick then 0 else p.click
    click_dwell_time := if noClick then 0 else p.click_dwell_time }

def replyWeight (c : Context) : Rat :=
  if original c && c.follows && c.followsBack then 5 + 15 else 5

-- All 31 weighted_terms, grouped for easier algebra. Eligibility gates on
-- zero-weight terms and the completion clamp simplify away at these defaults.
def interactions (c : Context) (p : Heads) : Rat :=
  0.708 * p.favorite + replyWeight c * p.reply + p.retweet +
  0.05 * p.photo_expand + 0 * p.video_open + 0.274 * p.click +
  0.2 * p.open_link + 0 * p.profile_click + 0 * p.vqv +
  2.118 * p.share + 5 * p.share_via_dm + 20 * p.share_via_copy_link +
  0.05 * p.dwell + 7 * p.quote + 0.05 * p.quoted_click + 0 * p.quoted_vqv

def attention (p : Heads) : Rat :=
  0.0075 * p.dwell_time + 0.385 * p.click_dwell_time +
  0.005 * (p.video_open * p.home_video_continuation_secs) * (1 + 0 * p.completion) +
  0 * (p.video_open * p.user_video_continuation_secs) +
  0.01 * (p.profile_click * p.home_profile_visit_secs)

def feedback (p : Heads) : Rat :=
  4 * p.follow_author - 61.8 * p.not_interested - 31.2 * p.block_author -
  58.8 * p.mute_author - 234 * p.report - 0.02 * p.not_dwelled

def other (p : Heads) : Rat :=
  0.02 * p.post_unexplored + 25 * p.post_video + 0 * p.grok_analyze +
  0.000225 * p.future_time_5m_centered_secs

def raw (c : Context) (p : Heads) := interactions c p + attention p + feedback p + other p

-- weights.rs sums only the listed discrete weights for normalization.
def offset (x : Rat) : Rat :=
  if x < 0 then (x + 385.82) / 456.29 * 0.001 else x + 0.001

def base (c : Context) (p : Heads) (cache : Option Rat) : Rat :=
  cache.getD (offset (raw c p))

theorem cached (c : Context) (p q : Heads) (s : Rat) :
    base c p (some s) = base c q (some s) := rfl

theorem offset_order (x y : Rat) (h : x < y) : offset x < offset y := by
  unfold offset
  split <;> split <;> grind

theorem reply_gain (c : Context) (p : Heads) (d : Rat) :
    raw c {p with reply := p.reply + d} = raw c p + replyWeight c * d := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem mutual_scope (c : Context) :
    replyWeight c = 20 ↔ original c && c.follows && c.followsBack := by
  unfold replyWeight
  split <;> grind

theorem masked_reply (c : Context) (p : Heads) (d : Rat) (s k : Bool) :
    raw c (mask {p with reply := d} true s k) = raw c (mask p true s k) := rfl

theorem like_gain (c : Context) (p : Heads) (d : Rat) :
    raw c {p with favorite := p.favorite + d} = raw c p + 0.708 * d := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem negative_tradeoff (c : Context) (p : Heads) (likes reports : Rat) :
    raw c p < raw c {p with favorite := p.favorite + likes, report := p.report + reports}
      ↔ 234 * reports < 0.708 * likes := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem more_likes_lower_score (c : Context) (p : Heads) :
    base c {p with favorite := p.favorite + 0.01, not_interested := p.not_interested + 0.0002} none
      < base c p none := by
  apply offset_order
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem link_gain (c : Context) (p : Heads) (d : Rat) :
    raw c {p with open_link := p.open_link + d} = raw c p + 0.2 * d := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem open_gain (c : Context) (p : Heads) (d : Rat) :
    raw c {p with video_open := p.video_open + d} =
    raw c p + 0.005 * d * p.home_video_continuation_secs := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem profile_gain (c : Context) (p : Heads) (d : Rat) :
    raw c {p with profile_click := p.profile_click + d} =
    raw c p + 0.01 * d * p.home_profile_visit_secs := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem completion_neutral (c : Context) (p : Heads) (d : Rat) :
    raw c {p with completion := d} = raw c p := by
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem centered_gap (x y mean : Rat) :
    0.000225 * (x - mean) - 0.000225 * (y - mean) = 0.000225 * (x - y) := by grind

-- Selected author_cold_start.rs gates. Age here and below is exact whole seconds.
def coldEligible (c : Context) (followers age views : Nat)
    (corpusOK positionOK languageOK : Bool) : Bool :=
  original c && followers ≤ 50000 && corpusOK && age ≤ 7200 && positionOK &&
    views < 200 && languageOK

theorem cold_limits (c : Context) (f a v : Nat) (b d l : Bool)
    (h : coldEligible c f a v b d l = true) :
    original c = true ∧ f ≤ 50000 ∧ a ≤ 7200 ∧ v < 200 := by
  simp [coldEligible] at h
  grind

theorem cold_boundary :
    coldEligible {} 50000 7200 199 true true true = true ∧
    coldEligible {} 50000 7200 200 true true true = false ∧
    coldEligible {} 5 1 1 true false true = false := by decide

def lift (s : Rat) (target : Option Rat) : Rat := target.elim s (max s)

theorem lift_bound (s t : Rat) :
    s ≤ lift s (some t) ∧ t ≤ lift s (some t) := by
  simp [lift, Rat.max_def]
  grind

-- k counts earlier entries for this author after sorting by adjusted score.
def diversity (k : Nat) : Rat := (1 - 0.25) * (0.5 : Rat) ^ k + 0.25

theorem first_three :
    diversity 0 = 1 ∧ diversity 1 = 0.625 ∧ diversity 2 = 0.4375 := by
  unfold diversity
  grind

theorem decay (k : Nat) :
    0.25 < diversity (k+1) ∧ diversity (k+1) < diversity k := by
  have hp : 0 < (0.5 : Rat)^k := Rat.pow_pos (by grind)
  unfold diversity
  rw [Rat.pow_succ]
  grind

def network (c : Context) : Rat :=
  if !c.follows || c.reply || c.repost then 0.75 else 1

def adjusted (c : Context) (s : Rat) (k : Nat) := s * diversity k * network c

theorem discovery_break_even (outside inside : Rat) (k : Nat) :
    adjusted {follows := false} outside k > adjusted {} inside k ↔
    3 * outside > 4 * inside := by
  have h : 0 < diversity k := by
    have hp : 0 < (0.5 : Rat)^k := Rat.pow_pos (by grind)
    unfold diversity
    grind
  change outside * diversity k * 0.75 > inside * diversity k * 1 ↔ _
  constructor
  · intro hgt
    apply Classical.byContradiction
    intro hnot
    have bad : 3 * outside ≤ 4 * inside := by grind
    have := Rat.mul_le_mul_of_nonneg_right bad (Rat.le_of_lt h)
    grind
  · intro hgt
    have := Rat.mul_lt_mul_of_pos_right hgt h
    grind

theorem different_author_can_win :
    adjusted {} 1 1 < adjusted {} 0.7 0 ∧ adjusted {} 1 0 > adjusted {} 0.7 0 := by
  simp only [adjusted, first_three.1, first_three.2.1]
  change 1 * 0.625 * (1 : Rat) < 0.7 * 1 * 1 ∧ 1 * (1 : Rat) * 1 > 0.7 * 1 * 1
  grind

-- First residual in the unwindowed greedy DPP. q is the quality factor,
-- r the cosine to the chosen item, with valid norms and first pivot > epsilon.
def residual (q r : Rat) := q*q - (q*r)*(q*r)

theorem dpp_contrast (q t : Rat) (h : 0.000001 < t*t) :
    residual q 1 = 0 ∧ residual t 0 > 0.000001 ∧ residual q 1 < residual t 0 := by
  unfold residual
  grind

-- On two candidates with the same conversation key, a strict improvement replaces
-- the earlier one. a and b are scores, the Boolean marks whether the second wins.
def replaceEarlier (a b : Rat) : Bool := b > a

theorem conversation_tie (a : Rat) : replaceEarlier a a = false := by
  simp [replaceEarlier]

-- Executable list model. External fields stand for upstream decisions. The supplied
-- target is the target score for the one selected candidate, if any. The order
-- after sorting is used to count earlier posts, with input order breaking ties.
structure Post where
  id : Nat
  author : Nat
  ctx : Context := {}
  heads : Heads := {}
  cache : Option Rat := none
  target : Option Rat := none
  age : Option Nat := some 0
  blockedOrMuted : Bool := false
  hasAncestors : Bool := false
  otherFilters : Bool := true
  keepAfterRank : Bool := true
  visible : Bool := true
  conversation : Nat

def accept (viewer : Nat) (p : Post) : Bool :=
  p.author != viewer && !p.blockedOrMuted && p.age.any (· ≤ 48*60*60) &&
    passesKind p.ctx p.hasAncestors false false false false && p.otherFilters

def strength (p : Post) := lift (base p.ctx p.heads p.cache) p.target

def before (p q : Post) : Bool := strength p ≥ strength q

def earlier (p : Post) (pool : List Post) : Nat :=
  (((pool.mergeSort before).takeWhile (·.id != p.id)).filter (·.author == p.author)).length

def value (pool : List Post) (p : Post) := adjusted p.ctx (strength p) (earlier p pool)

def ordered (pool : List Post) :=
  (pool.filter (·.keepAfterRank)).mergeSort (fun p q => value pool p ≥ value pool q)

-- For sorted output with no intervening score changes, first in each conversation wins.
def uniqueConvos : List Post → List Post
  | [] => []
  | p :: ps => p :: (uniqueConvos ps).filter (·.conversation != p.conversation)

def feed (viewer : Nat) (retrieved : List Post) :=
  uniqueConvos (((ordered (retrieved.filter (accept viewer))).take 50).filter (·.visible))

theorem convos_subset (xs : List Post) (p : Post) (h : p ∈ uniqueConvos xs) : p ∈ xs := by
  induction xs with
  | nil => simp [uniqueConvos] at h
  | cons a xs ih =>
    simp only [uniqueConvos, List.mem_cons, List.mem_filter] at h
    exact List.mem_cons.mpr (h.imp_right fun k => ih k.1)

theorem one_per_conversation (xs : List Post) :
    ((uniqueConvos xs).map (·.conversation)).Nodup := by
  induction xs with
  | nil => simp [uniqueConvos]
  | cons a xs ih =>
    simp only [uniqueConvos, List.map_cons, List.nodup_cons]
    constructor
    · simp
    · exact ih.sublist ((List.filter_sublist).map _)

theorem must_qualify (v : Nat) (xs : List Post) (p : Post) (h : p ∈ feed v xs) :
    p ∈ xs ∧ accept v p = true ∧ p.keepAfterRank = true ∧ p.visible = true := by
  have hh := List.mem_filter.mp (convos_subset _ _ h)
  have ht := List.mem_of_mem_take hh.1
  unfold ordered at ht
  have hp := List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp ht)
  exact ⟨(List.mem_filter.mp hp.1).1, (List.mem_filter.mp hp.1).2, hp.2, hh.2⟩

theorem hard_gates (v : Nat) (xs : List Post) (p : Post) (h : p ∈ feed v xs) :
    p.author ≠ v ∧ p.blockedOrMuted = false ∧
    (∃ a, p.age = some a ∧ a ≤ 172800) ∧ (p.ctx.follows = false → original p.ctx = true) := by
  have ha := (must_qualify v xs p h).2.1
  cases he : p.age with
  | none => simp [accept, he] at ha
  | some a =>
    simp [accept, he] at ha
    refine ⟨by grind, by grind, ⟨a, rfl, by grind⟩, ?_⟩
    intro hn
    rw [discovery_default _ hn] at ha
    grind

theorem organic_limit (v : Nat) (xs : List Post) : (feed v xs).length ≤ 50 := by
  have aux (ys : List Post) : (uniqueConvos ys).length ≤ ys.length := by
    induction ys with
    | nil => simp [uniqueConvos]
    | cons y ys ih =>
      simp only [uniqueConvos, List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ih)
  exact Nat.le_trans (aux _) (Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _))

-- A content-dedup collision on a source post or shared media ID, after
-- combining the original, quote and media source post IDs into one list.
def collision (seen ids : List Nat) := ids.any fun i => i != 0 && seen.contains i

theorem shared_id (seen ids : List Nat) (i : Nat) (h : i ≠ 0) (a : i ∈ seen) (b : i ∈ ids) :
    collision seen ids = true := by
  apply List.any_eq_true.mpr
  exact ⟨i, b, by simp [h,a]⟩

theorem served_overlap (served related : List Nat) :
    (!(related.any served.contains)) = true ↔ ∀ i ∈ related, i ∉ served := by
  simp [List.any_eq_false]

theorem copy_vs_reply (c : Context) (p : Heads) (d : Rat) (h : replyWeight c = 5) :
    raw c {p with share_via_copy_link := p.share_via_copy_link + d} =
    raw c {p with reply := p.reply + 4*d} := by
  rw [reply_gain, h]
  simp only [raw, interactions, attention, feedback, other]
  grind

theorem like_interest_delta (c : Context) (p : Heads) (l n : Rat) :
    raw c {p with favorite := p.favorite + l, not_interested := p.not_interested + n}
      - raw c p = 0.708*l - 61.8*n := by
  simp only [raw, interactions, attention, feedback, other]
  grind

-- The post with the greater score takes the first spot for this author,
-- even when the weaker post came first in the input list.
theorem pool_order (a b : Post) (hid : a.id ≠ b.id)
    (same : a.author = b.author) (higher : strength a > strength b) :
    earlier a [b,a] = 0 ∧ earlier b [b,a] = 1 := by
  have h : before b a = false := by simp [before]; grind
  have swap : [b,a].mergeSort before = [a,b] := by
    simp [h]
  simp [earlier, swap, hid, same]

end ForYou
