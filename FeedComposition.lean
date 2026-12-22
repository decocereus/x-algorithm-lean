import Delivery
import RequestFlow

/-! # X's blender inside a whole For You request

`RequestFlow.lean` follows a request to its response, but takes the blender as an
argument and assumes what it does to posts. `Delivery.lean` models X's blenders and
module insertion, but on its own item types. This file joins them. It turns wire
items into the blender's items, runs `Delivery.forYouSelect`, and finds the chosen
wire items again. So the assumption becomes a theorem, and results about ads reach
the response. Nothing here replaces the blender by a simpler one.

The definitions are written by hand from xai-org/x-algorithm at
`706805eb64838b32149655d53aad106794f71122`. `notes/FeedComposition.md` lists what is
left out. `checks/FeedComposition.py` runs these definitions beside X's Rust. -/

namespace ForYou.FeedComposition
open Delivery (SubBag)
open Entry (FeedItem added bare shownPosts)
open RequestFlow (Config Stages Answers FQuery u64 posts postItems Runs facts feedQuery feedItems
  outerQuery feedSize)

/-! ## 1. One reading of the wire for both models -/

/-- The value of an `f32` with these bits. -/
def float32 (bits : Nat) : XFilters.F64 :=
  let negative : Bool := bits / 2 ^ 31 % 2 == 1
  let e : Nat := bits / 2 ^ 23 % 256
  let m : Nat := bits % 2 ^ 23
  let signed (r : Rat) : XFilters.F64 := .fin (if negative then -r else r)
  if e = 255 then if m ≠ 0 then .nan else if negative then .ninf else .pinf
  else if e = 0 then signed (mkRat m (2 ^ 149))
  else if 150 ≤ e then signed (((2 ^ 23 + m) * 2 ^ (e - 150) : Nat) : Rat)
  else signed (mkRat (2 ^ 23 + m) (2 ^ (150 - e)))

/-- `Delivery.lean` has only rationals. Infinities sit outside the `f32` range, so
they still compare correctly. NaN becomes 0, which gives the right answer to
`score >= 1.0` but not to a sort. -/
def real : XFilters.F64 → Rat
  | .fin r => r
  | .pinf => 2 ^ 128
  | .ninf => -2 ^ 128
  | .nan => 0

/-- `ScoredPost::brand_safety_verdict()`. An unknown number reads as unspecified. -/
def verdict : Int → Delivery.Verdict
  | 1 => .safe | 2 => .low | 3 => .medium | 4 => .high | _ => .unspecified

/-- `Filters.lean` has no unspecified verdict. No filter tells it from safe. -/
def filterVerdict : Int → XFilters.Verdict
  | 2 => .low | 3 => .medium | 4 => .high | _ => .safe

/-- What the feed stages read beyond `RequestFlow.Config`. The verdicts, `f32`
values and keyword matches of `base` are replaced, so that the ad blender and the
served-post filter read the same facts. -/
structure Wiring where
  base : Config := {}
  /-- The blender that `AdsBlenderType` names, set up for this query and page. -/
  blender : Entry.Query → List Delivery.Post → Delivery.Blender := fun _ _ => .slotSpread {}
  impression : String → Nat := fun _ => 0
  insertPosition : String → Int := fun _ => 0
  /-- Numbers for ad keywords, and those that the tokenizer finds in a text. -/
  keyword : String → Nat := fun _ => 0
  found : String → List Nat := fun _ => []

/-- `VideoCarouselPosition`, which the carousel filter reads too. -/
def Wiring.carouselPosition (w : Wiring) (q : Entry.Query) : Nat :=
  (w.base.settings q.switchInputs).filters.videoCarouselPosition

def Wiring.config (w : Wiring) : Config :=
  { w.base with
    verdict := filterVerdict
    sfa := float32
    ext := { w.base.ext with
      adKeyword := fun a p => a.keywords.any fun k => (w.found p.text).contains (w.keyword k) }
    ranks := w.base.ranks }

/-- `RequestFlow.facts` of a post. -/
def postFacts (p : Entry.Post) : XFilters.FPost where
  id := u64 p.tweetId
  author := u64 p.authorId
  retweetOf := u64 p.retweetedTweetId
  retweetUser := u64 p.retweetedUserId
  quotedUser := u64 p.quotedUserId
  replyTo := u64 p.inReplyToTweetId
  ancestors := p.ancestors.map u64
  ancestorUsers := p.ancestorUsers.map u64
  verdict := filterVerdict p.brandSafetyVerdict
  sfa := p.sfaScore.map float32
  text := p.tweetText

theorem facts_post (w : Wiring) (n : Int) (p : Entry.Post) :
    RequestFlow.facts w.config ⟨n, .post p⟩ = .post (postFacts p) := rfl

/-- What the blender reads of a post. The wire fields are `u64`. -/
def postView (w : Wiring) (p : Entry.Post) : Delivery.Post :=
  let f := postFacts p
  { id := f.id.toNat, author := f.author.toNat, rtId := f.retweetOf.toNat
    rtUser := f.retweetUser.toNat, quotedUser := f.quotedUser.toNat, inReplyTo := f.replyTo.toNat
    ancestors := f.ancestors.map (·.toNat), ancestorUsers := f.ancestorUsers.map (·.toNat)
    score := real (float32 p.score), verdict := verdict p.brandSafetyVerdict
    sfa := f.sfa.map real, dwell := p.predictedDwellSec.map (real ∘ float32)
    words := w.found p.tweetText }

def riskView : XFilters.Risk → Delivery.Risk
  | .unknown => .unknown | .low => .low | .ias => .ias | .medium => .medium | .high => .high

def adView (w : Wiring) (s : String) : Delivery.Ad :=
  let a := w.base.ad s
  { id := w.impression s, postId := a.postId.toUInt64.toNat, author := a.author.toInt
    risk := riskView a.risk, handles := a.handles.map (·.toUInt64.toNat)
    keywords := a.keywords.map w.keyword, pos := w.insertPosition s }

/-- A wire item as the blender's item. An unset item is skipped by the blender. -/
def view (w : Wiring) : Entry.Item → Option Delivery.Item
  | .post p => some (.post (postView w p))
  | .pushToHome p => some (.push { id := p.tweetId, inReplyTo := p.inReplyToTweetId })
  | .ad s => some (.ad (adView w s))
  | .whoToFollow _ => some (.wtf 0)
  | .prompt _ => some (.prompt 0)
  | .frame f => some (.frame f.route f.occurrence)
  | .survey => some (.survey 0)
  | .carousel vs => some (.carousel (vs.map (·.tweetId)))
  | .unset => none

/-! ### Both models agree on which posts an ad may touch -/

/-- `NeighbourChecker::fit` on the filters' facts. -/
def fits (w : Wiring) (a : XFilters.Ad) (p : XFilters.FPost) : Bool :=
  p.verdict != .high && (p.verdict != .medium || a.risk == .high) &&
    !XFilters.lowRiskBlocks a p && !XFilters.handleBlocks a p && !w.config.ext.adKeyword a p

theorem sfa_le (s : XFilters.F64) : XFilters.F64.le (.fin 1) s = decide (1 ≤ real s) := by
  cases s with
  | fin r =>
    show (true && true && !decide (r < 1)) = decide (1 ≤ r)
    by_cases h : r < 1
    · simp [h, Rat.not_le.2 h]
    · simp [h, Rat.not_lt.1 h]
  | _ => decide +kernel

theorem low_agrees (w : Wiring) (s : String) (p : Entry.Post) :
    (Delivery.lowRiskBlock (adView w s) [postView w p]).isNone =
      !XFilters.lowRiskBlocks (w.base.ad s) (postFacts p) := by
  have v : ((postView w p).verdict == .low) = ((postFacts p).verdict == .low) := by
    simp only [postView, postFacts, verdict, filterVerdict]
    split <;> first | rfl | (split <;> first | rfl | simp_all)
  have r : (postView w p).sfa.all (fun x => decide (1 ≤ x)) =
      (postFacts p).sfa.all fun x => XFilters.F64.le (.fin 1) x := by
    simp only [postView, postFacts]
    cases p.sfaScore <;> simp [sfa_le]
  have k1 : (adView w s).sensitive = ((w.base.ad s).risk == .low || (w.base.ad s).risk == .ias) := by
    simp only [Delivery.Ad.sensitive, adView]; cases (w.base.ad s).risk <;> rfl
  have k2 : ((adView w s).risk == .ias) = ((w.base.ad s).risk == .ias) := by
    simp only [adView]; cases (w.base.ad s).risk <;> rfl
  unfold Delivery.lowRiskBlock XFilters.lowRiskBlocks
  simp only [List.find?_cons, List.find?_nil, v, r, k1, k2]
  cases ((w.base.ad s).risk == .low || (w.base.ad s).risk == .ias) <;>
    cases ((postFacts p).verdict == .low ||
      ((w.base.ad s).risk == .ias && !(postFacts p).sfa.all fun x => XFilters.F64.le (.fin 1) x)) <;>
    simp_all

theorem u64_mem {i : UInt64} {hs : List Int64} :
    (hs.map (·.toUInt64.toNat)).contains i.toNat = hs.contains i.toInt64 := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    have : j.toUInt64 = i := UInt64.toNat_inj.1 e
    rw [← this, Int64.toInt64_toUInt64]; exact hj
  · intro h; exact ⟨_, h, by simp⟩

theorem handle_agrees (w : Wiring) (s : String) (p : Entry.Post) :
    (Delivery.handleBlock (adView w s) [postView w p]).isNone =
      !XFilters.handleBlocks (w.base.ad s) (postFacts p) := by
  have ids : [(postView w p).author, (postView w p).rtUser, (postView w p).quotedUser] ++
      (postView w p).ancestorUsers = ((postFacts p).author :: (postFacts p).retweetUser ::
        (postFacts p).quotedUser :: (postFacts p).ancestorUsers).map (·.toNat) := rfl
  have nz (i : UInt64) : (i.toNat != 0) = (i != 0) := by
    rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  unfold Delivery.handleBlock XFilters.handleBlocks
  rw [List.findSome?_cons, List.findSome?_nil, ids, List.find?_map]
  have hs : (adView w s).handles = (w.base.ad s).handles.map (·.toUInt64.toNat) := rfl
  rw [hs]
  have f : ((fun i => i != 0 && ((w.base.ad s).handles.map (·.toUInt64.toNat)).contains i) ∘
      fun (i : UInt64) => i.toNat) = fun u => u != 0 && (w.base.ad s).handles.contains u.toInt64 := by
    funext i; simp only [Function.comp, nz, u64_mem]
  rw [f]
  generalize (postFacts p).author :: _ = us
  cases h : us.find? fun u => u != 0 && (w.base.ad s).handles.contains u.toInt64 with
  | none =>
    have : (us.any fun u => u != 0 && (w.base.ad s).handles.contains u.toInt64) = false := by
      rw [List.any_eq_false]; exact List.find?_eq_none.1 h
    rw [this]; rfl
  | some u =>
    have : (us.any fun u => u != 0 && (w.base.ad s).handles.contains u.toInt64) = true :=
      List.any_eq_true.2 ⟨u, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    rw [this]; rfl

theorem keyword_agrees (w : Wiring) (s : String) (p : Entry.Post) :
    (Delivery.keywordBlock (adView w s) [postView w p]).isNone =
      !w.config.ext.adKeyword (w.base.ad s) (postFacts p) := by
  show _ = !(w.base.ad s).keywords.any fun k => (w.found p.tweetText).contains (w.keyword k)
  unfold Delivery.keywordBlock
  rw [List.findSome?_cons, List.findSome?_nil]
  have ks : (adView w s).keywords = (w.base.ad s).keywords.map w.keyword := rfl
  have ws : (postView w p).words = w.found p.tweetText := rfl
  rw [ks, ws, List.find?_map]
  cases h : (w.base.ad s).keywords.find? ((w.found p.tweetText).contains ∘ w.keyword) with
  | none =>
    have : ((w.base.ad s).keywords.any fun k => (w.found p.tweetText).contains (w.keyword k)) = false := by
      rw [List.any_eq_false]; exact List.find?_eq_none.1 h
    rw [this]; rfl
  | some k =>
    have : ((w.base.ad s).keywords.any fun k => (w.found p.tweetText).contains (w.keyword k)) = true :=
      List.any_eq_true.2 ⟨k, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    rw [this]; rfl

/-- The blender's neighbour test and the filters' facts give one answer. -/
theorem compatible_agrees (w : Wiring) (s : String) (p : Entry.Post) :
    Delivery.compatible (adView w s) (postView w p) = fits w (w.base.ad s) (postFacts p) := by
  have pair : (Delivery.pairBlock (adView w s) [postView w p]).isNone =
      (!XFilters.lowRiskBlocks (w.base.ad s) (postFacts p) &&
        !XFilters.handleBlocks (w.base.ad s) (postFacts p) &&
        !w.config.ext.adKeyword (w.base.ad s) (postFacts p)) := by
    rw [← low_agrees, ← handle_agrees, ← keyword_agrees, Delivery.pairBlock]
    cases Delivery.lowRiskBlock (adView w s) [postView w p] <;>
      cases Delivery.handleBlock (adView w s) [postView w p] <;>
      cases Delivery.keywordBlock (adView w s) [postView w p] <;> rfl
  have risk : (adView w s).bsrHigh = ((w.base.ad s).risk == .high) := by
    simp only [Delivery.Ad.bsrHigh, adView]; cases (w.base.ad s).risk <;> rfl
  have hi : ((postView w p).verdict == .high) = ((postFacts p).verdict == .high) := by
    simp only [postView, postFacts, verdict, filterVerdict]
    split <;> first | rfl | (split <;> first | rfl | simp_all)
  have med : ((postView w p).verdict == .medium) = ((postFacts p).verdict == .medium) := by
    simp only [postView, postFacts, verdict, filterVerdict]
    split <;> first | rfl | (split <;> first | rfl | simp_all)
  unfold Delivery.compatible Delivery.fit fits
  rw [Bool.and_assoc, Bool.and_assoc, ← Bool.and_assoc (!XFilters.lowRiskBlocks _ _), ← pair, hi, med, risk]
  simp only [bne]
  cases (postFacts p).verdict == .high <;> cases (postFacts p).verdict == .medium <;>
    cases (w.base.ad s).risk == .high <;>
    cases Delivery.pairBlock (adView w s) [postView w p] <;> rfl

/-! ## 2. From the blender's items back to wire items -/

/-- For each wanted view, the first wire item that has it and is still unused. -/
def pull {α β : Type} [DecidableEq β] (see : α → Option β) : List β → List α → List α
  | [], _ => []
  | b :: bs, pool => match pool.find? (see · = some b) with
    | none => pull see bs pool
    | some a => a :: pull see bs (pool.eraseP (see · = some b))

theorem found_perm {α : Type} {p : α → Bool} {a : α} : ∀ {pool : List α}, pool.find? p = some a →
    (a :: pool.eraseP p).Perm pool
  | x :: xs, h => by
    rw [List.find?_cons] at h
    rw [List.eraseP_cons]
    cases hx : p x with
    | true => simp only [hx, Option.some.injEq] at h; subst h; exact .refl _
    | false =>
      simp only [hx] at h
      exact (List.Perm.swap ..).trans ((found_perm h).cons x)

/-- Pulling never invents, repeats or edits a wire item. -/
theorem pull_bag {α β : Type} [DecidableEq β] (see : α → Option β) :
    ∀ (bs : List β) (pool : List α), SubBag (pull see bs pool) pool
  | [], pool => ⟨pool, .refl _⟩
  | b :: bs, pool => by
    unfold pull
    split
    · exact pull_bag see bs pool
    · next a h =>
      obtain ⟨r, hr⟩ := pull_bag see bs (pool.eraseP (see · = some b))
      exact ⟨r, (hr.cons a).trans (found_perm h)⟩

theorem bag_count {α : Type} [DecidableEq α] {xs ys : List α} :
    SubBag xs ys ↔ ∀ z, xs.count z ≤ ys.count z := by
  constructor
  · rintro ⟨r, h⟩ z
    rw [← h.count_eq z, List.count_append]; omega
  · intro h
    induction xs generalizing ys with
    | nil => exact ⟨ys, .refl _⟩
    | cons x xs ih =>
      have hx : x ∈ ys := List.count_pos_iff.1 (by have := h x; rw [List.count_cons_self] at this; omega)
      obtain ⟨r, hr⟩ := ih (ys := ys.erase x) fun z => by
        have := h z
        rw [List.count_cons] at this
        rw [List.count_erase]
        split at this <;> simp_all <;> omega
      exact ⟨r, (hr.cons x).trans (List.perm_cons_erase hx).symm⟩

/-- When every wanted view is there, each comes back in its place. -/
theorem pull_view {α β : Type} [DecidableEq β] (see : α → Option β) :
    ∀ (bs : List β) (pool : List α), SubBag bs (pool.filterMap see) →
      (pull see bs pool).map see = bs.map some
  | [], _, _ => rfl
  | b :: bs, pool, h => by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 (h.mem List.mem_cons_self)
    unfold pull
    split
    · next n => exact absurd (List.find?_eq_none.1 n a ha) (by simp [e])
    · next a h' =>
      have ea : see a = some b := by simpa using List.find?_some h'
      have p := (found_perm h').filterMap see
      rw [List.filterMap_cons_some ea] at p
      rw [List.map_cons, List.map_cons, ea, pull_view see bs _ (bag_count.2 fun z => ?_)]
      have := bag_count.1 h z
      rw [← p.count_eq z, List.count_cons, List.count_cons] at this
      omega

/-- If no two items look alike, there is only one way to do it. -/
theorem pull_unique {α β : Type} [DecidableEq β] {see : α → Option β} {bs : List β} {pool ys : List α}
    (apart : ∀ a ∈ pool, ∀ b ∈ pool, see a = see b → a = b)
    (hy : ∀ y ∈ ys, y ∈ pool) (e : ys.map see = bs.map some) (h : SubBag bs (pool.filterMap see)) :
    ys = pull see bs pool := by
  have key := e.trans (pull_view see bs pool h).symm
  have mem : ∀ y ∈ pull see bs pool, y ∈ pool := fun y hy => (pull_bag see bs pool).mem hy
  generalize pull see bs pool = zs at key mem
  clear e h
  induction ys generalizing zs with
  | nil => cases zs with
    | nil => rfl
    | cons z zs => cases key
  | cons y ys ih => cases zs with
    | nil => cases key
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq] at key
      rw [apart y (hy y List.mem_cons_self) z (mem z List.mem_cons_self) key.1,
        ih (fun y h => hy y (List.mem_cons_of_mem _ h)) zs key.2 fun y h => mem y (List.mem_cons_of_mem _ h)]

/-! ## 3. The blender uses only what it was given

`Delivery.lean` proves this for posts and ads. The modules need it too, frames
included, because their payloads have to be found again. -/

theorem ite_le (c : Prop) [Decidable c] (n : Nat) : (if c then n else 0) ≤ n := by split <;> omega

theorem count_zip {α : Type} [DecidableEq α] (ns : List Nat) (xs : List α) (z : α) :
    ((ns.zip xs).map (·.2)).count z ≤ xs.count z := by
  induction ns generalizing xs with
  | nil => simp
  | cons n ns ih => cases xs with
    | nil => simp
    | cons x xs => have := ih xs; simp only [List.zip_cons_cons, List.map_cons, List.count_cons]; omega

theorem count_filter_le {α : Type} [DecidableEq α] (p : α → Bool) (xs : List α) (z : α) :
    (xs.filter p).count z ≤ if p z then xs.count z else 0 := by
  split
  · exact List.filter_sublist.count_le z
  · next h => exact Nat.le_of_eq (List.count_eq_zero.2 fun k => h (List.mem_filter.1 k).2)

theorem count_eraseDups {α : Type} [DecidableEq α] (z : α) : ∀ (n : Nat) (xs : List α), xs.length ≤ n →
    xs.eraseDups.count z ≤ xs.count z
  | _, [], _ => Nat.le_refl _
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, x :: xs, h => by
    rw [List.eraseDups_cons, List.count_cons, List.count_cons]
    have a := count_eraseDups z n (xs.filter fun b => !b == x)
      (Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ h))
    have b := (List.filter_sublist (l := xs) (p := fun b => !b == x)).count_le z
    omega

/-- A planned frame is a fetched frame, and none is planned twice. -/
theorem planned_bag (fs : List Delivery.Frame) (len : Nat) :
    SubBag ((Delivery.planFrames fs len).map (·.2)) fs := by
  refine bag_count.2 fun z => ?_
  have once : (fs.eraseDups).count z ≤ fs.count z := count_eraseDups z _ fs (Nat.le_refl _)
  refine Nat.le_trans ?_ once
  unfold Delivery.planFrames
  generalize fs.eraseDups = us
  rw [List.map_take]
  refine Nat.le_trans ((List.take_sublist ..).count_le z) ?_
  rw [((List.mergeSort_perm ..).map _).count_eq, List.map_append, List.count_append, List.map_map]
  have pin : ((((us.filterMap fun f => match Delivery.placement f.1 with
      | some (.pinned r) => some (r, f) | _ => none).mergeSort fun a b => decide (a.1 ≤ b.1)).map
        ((fun (x : Nat × Delivery.Frame) => x.2) ∘ fun (x : Nat × Delivery.Frame) => (0, x.2)))).count z ≤
      if (match Delivery.placement z.1 with | some (.pinned _) => true | _ => false) = true
        then us.count z else 0 := by
    rw [((List.mergeSort_perm ..).map _).count_eq]
    refine Nat.le_trans (Nat.le_of_eq ?_) (count_filter_le (fun f : Delivery.Frame =>
      match Delivery.placement f.1 with | some (.pinned _) => true | _ => false) us z)
    congr 1
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases h : Delivery.placement u.1 with
      | none => simpa [h] using ih
      | some p => cases p <;> simpa [h] using ih
  have slot (r : String) (ns : List Nat) :
      ((ns.zip ((us.filter (·.1 == r)).mergeSort fun a b => decide (a.2 ≤ b.2))).map (·.2)).count z ≤
        if z.1 == r then us.count z else 0 := by
    refine Nat.le_trans (count_zip _ _ z) ?_
    rw [(List.mergeSort_perm ..).count_eq]
    exact count_filter_le (fun f : Delivery.Frame => f.1 == r) us z
  have a := slot "/cards/nfl/timeline/card" ((Delivery.Place.every 7 7).slots len)
  have b := slot "/grokbot/black_friday" ((Delivery.Place.at 3).slots len)
  have c := slot "/grokbot/suggested_tasks" ((Delivery.Place.at 3).slots len)
  have p1 : Delivery.placement "/cards/nfl/timeline/card" = some (.every 7 7) := by
    simp [Delivery.placement]
  have p2 : Delivery.placement "/grokbot/black_friday" = some (.at 3) := by simp [Delivery.placement]
  have p3 : Delivery.placement "/grokbot/suggested_tasks" = some (.at 3) := by simp [Delivery.placement]
  simp only [Delivery.slottedRoutes, List.flatMap_cons, List.flatMap_nil, p1, p2, p3, List.append_nil,
    List.map_append, List.count_append]
  refine Nat.le_trans (Nat.add_le_add_right pin _) ?_
  by_cases h1 : z.1 = "/cards/nfl/timeline/card"
  · rw [ite_eq_right (by rw [h1, p1]; decide)]
    rw [ite_eq_left (by rw [h1]; decide)] at a
    rw [ite_eq_right (by rw [h1]; decide)] at b c
    omega
  · rw [ite_eq_right (by simpa using h1)] at a
    by_cases h2 : z.1 = "/grokbot/black_friday"
    · rw [ite_eq_right (by rw [h2, p2]; decide)]
      rw [ite_eq_left (by rw [h2]; decide)] at b
      rw [ite_eq_right (by rw [h2]; decide)] at c
      omega
    · rw [ite_eq_right (by simpa using h2)] at b
      by_cases h3 : z.1 = "/grokbot/suggested_tasks"
      · rw [ite_eq_right (by rw [h3, p3]; decide)]
        rw [ite_eq_left (by rw [h3]; decide)] at c
        omega
      · rw [ite_eq_right (by simpa using h3)] at c
        refine Nat.le_trans (Nat.add_le_add_right (ite_le _ _) _) ?_
        omega

/-- The modules that `addModules` puts in, given how long the feed is when frames
are planned. -/
def inserted (m : Delivery.Modules) (len : Nat) : List Delivery.Item :=
  m.prompts.map .prompt ++ (m.wtf.head?.map .wtf).toList ++
  (if m.wtf.isEmpty then m.carousel.map .carousel else none).toList ++ (m.push.map .push).toList ++
  (Delivery.planFrames m.frames len).map (fun x => .frame x.2.1 x.2.2) ++ (m.survey.map .survey).toList

theorem insertAt_perm (n : Nat) (m : Option Delivery.Item) (xs : List Delivery.Item) :
    (Delivery.insertAt n m xs).Perm (xs ++ m.toList) := by
  cases m with
  | none => simp [Delivery.insertAt]
  | some m =>
    exact (List.perm_insertIdx m xs (Nat.min_le_right _ _)).trans (List.perm_append_comm (l₁ := [m]))

theorem insertPrompts_perm (ps : List Nat) : ∀ (i : Nat) (xs : List Delivery.Item), i ≤ xs.length →
    (Delivery.insertPrompts ps i xs).Perm (xs ++ ps.map .prompt) := by
  induction ps with
  | nil => intro i xs _; simp [Delivery.insertPrompts]
  | cons p ps ih =>
    intro i xs h
    refine (ih (i + 1) _ (by rw [List.length_insertIdx_of_le_length h]; omega)).trans ?_
    exact ((List.perm_insertIdx _ xs h).append_right _).trans List.perm_middle.symm

theorem insertPlanned_perm (ps : List (Nat × Delivery.Frame)) : ∀ (n k : Nat) (xs : List Delivery.Item),
    (Delivery.insertPlanned ps n k xs).Perm (xs ++ ps.map fun x => .frame x.2.1 x.2.2) := by
  induction ps with
  | nil => intro n k xs; simp [Delivery.insertPlanned]
  | cons p ps ih =>
    intro n k xs
    refine (ih _ _ _).trans ?_
    exact ((List.perm_insertIdx _ xs (Nat.min_le_right _ _)).append_right _).trans List.perm_middle.symm

theorem addModules_perm (pos : Nat) (m : Delivery.Modules) (xs : List Delivery.Item) :
    ∃ len, (Delivery.addModules pos m xs).Perm (xs ++ inserted m len) := by
  unfold Delivery.addModules Delivery.insertFrames inserted
  simp only
  apply Exists.intro
  refine (insertAt_perm _ _ _).trans ?_
  simp only [← List.append_assoc]
  refine .append_right _ ((insertPlanned_perm _ _ _ _).trans (.append_right _ ?_))
  refine (insertAt_perm _ _ _).trans (.append_right _ ?_)
  refine (insertAt_perm _ _ _).trans (.append_right _ ?_)
  refine (insertAt_perm _ _ _).trans (.append_right _ ?_)
  exact insertPrompts_perm _ 0 xs (Nat.zero_le _)

theorem kinds_count (xs : List Delivery.Item) (z : Delivery.Item) : xs.count z =
    ((Delivery.postsOf xs).map Delivery.Item.post).count z + ((Delivery.adsOf xs).map Delivery.Item.ad).count z +
    ((xs.filterMap fun | .prompt i => some i | _ => none).map Delivery.Item.prompt).count z +
    ((xs.filterMap fun | .wtf i => some i | _ => none).map Delivery.Item.wtf).count z +
    ((xs.filterMap fun | .carousel v => some v | _ => none).map Delivery.Item.carousel).count z +
    ((xs.filterMap fun | .push p => some p | _ => none).map Delivery.Item.push).count z +
    ((xs.filterMap fun | .frame r o => some (r, o) | _ => none).map
      fun f : Delivery.Frame => Delivery.Item.frame f.1 f.2).count z +
    ((xs.filterMap fun | .survey i => some i | _ => none).map Delivery.Item.survey).count z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.filterMap_cons, Delivery.postsOf, Delivery.adsOf, Delivery.Item.post?, Delivery.Item.ad?,
      List.count_cons] at ih ⊢ <;> omega

theorem count_organic (out : List Delivery.Item) (h : Delivery.Organic out) (z : Delivery.Item) :
    out.count z = ((Delivery.postsOf out).map Delivery.Item.post).count z +
      ((Delivery.adsOf out).map Delivery.Item.ad).count z := by
  induction out with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h x List.mem_cons_self with ⟨p, rfl⟩ | ⟨a, rfl⟩ <;>
      simp [List.filterMap_cons, Delivery.postsOf, Delivery.adsOf, Delivery.Item.post?, Delivery.Item.ad?, List.count_cons] at this ⊢ <;>
      omega

theorem last_bag {α : Type} (xs : List α) : SubBag xs.getLast?.toList xs := by
  cases h : xs.getLast? with
  | none => exact ⟨xs, by simp⟩
  | some a =>
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h
    exact ⟨l, List.perm_append_comm⟩

theorem head_bag {α : Type} (xs : List α) : SubBag xs.head?.toList xs := by
  cases xs with
  | nil => exact .refl _
  | cons x xs => exact ⟨xs, .refl _⟩

/-- **`BlenderSelector` returns, and uses each item it was given at most once.**
This covers all kinds of item and every blender. -/
theorem select_bag (q : Delivery.FeedQuery) (xs : List Delivery.Item) :
    ∃ s, Delivery.forYouSelect q xs = some s ∧ SubBag s.items xs := by
  cases ads : q.adsOnly with
  | true =>
    refine ⟨_, by simp only [Delivery.forYouSelect, ads, ite_true]; rfl, bag_count.2 fun z => ?_⟩
    have := kinds_count xs z
    show ((Delivery.adsOf xs).map Delivery.Item.ad).count z ≤ _
    omega
  | false =>
    obtain ⟨out, drops, run, organic, hp, ha, -⟩ :=
      Delivery.blender_total q.blender (Delivery.postsOf xs) (Delivery.adsOf xs)
    refine ⟨_, by simp only [Delivery.forYouSelect, ads, Bool.false_eq_true, ite_false, run, Option.map_some]; rfl, ?_⟩
    obtain ⟨len, perm⟩ := addModules_perm q.carouselPosition (Delivery.modulesOf xs) out
    refine (SubBag.of_perm perm).trans (bag_count.2 fun z => ?_)
    have p := bag_count.1 (hp.map Delivery.Item.post) z
    have a := bag_count.1 (ha.map Delivery.Item.ad) z
    have o := count_organic out organic z
    have k := kinds_count xs z
    have w := bag_count.1 ((head_bag (Delivery.modulesOf xs).wtf).map Delivery.Item.wtf) z
    have c := bag_count.1 ((last_bag (xs.filterMap fun | .carousel v => some v | _ => none)).map
      Delivery.Item.carousel) z
    have u := bag_count.1 ((last_bag (xs.filterMap fun | .push p => some p | _ => none)).map
      Delivery.Item.push) z
    have s := bag_count.1 ((last_bag (xs.filterMap fun | .survey i => some i | _ => none)).map
      Delivery.Item.survey) z
    have f := bag_count.1 ((planned_bag (Delivery.modulesOf xs).frames len).map
      fun f => Delivery.Item.frame f.1 f.2) z
    rw [List.map_map] at f
    have c' : ((if (Delivery.modulesOf xs).wtf.isEmpty then
        (Delivery.modulesOf xs).carousel.map Delivery.Item.carousel else none).toList).count z ≤
        ((xs.filterMap fun | .carousel v => some v | _ => none).map Delivery.Item.carousel).count z := by
      split
      · rw [Delivery.toList_map]; exact c
      · exact Nat.zero_le _
    simp only [inserted, List.count_append, Delivery.toList_map]
    rw [o, k]
    simp only [← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add p a) (Nat.le_refl _)) w) c') u) f) s

/-! ## 4. The blender on wire items -/

/-- The modules of which `partition_feed_items` keeps the last one. -/
def lastWins : Entry.Item → Bool
  | .pushToHome _ | .survey | .carousel _ => true
  | _ => false

/-- The input in the order in which equal-looking items are used up. -/
def pool (xs : List Entry.Item) : List Entry.Item :=
  xs.filter (!lastWins ·) ++ (xs.filter lastWins).reverse

theorem pool_perm (xs : List Entry.Item) : (pool xs).Perm xs := by
  have := List.filter_append_perm (fun x => !lastWins x) xs
  simp only [Bool.not_not] at this
  exact (List.Perm.append_left _ (List.reverse_perm _)).trans this

/-- The query as `BlenderSelector` reads it. -/
def selectorQuery (w : Wiring) (q : Entry.Query) (xs : List Delivery.Item) : Delivery.FeedQuery where
  blender := w.blender q (Delivery.postsOf xs)
  adsOnly := (w.base.settings q.switchInputs).adsOnly
  carouselPosition := w.carouselPosition q

def views (w : Wiring) (xs : List Entry.Item) : List Delivery.Item := xs.filterMap (view w)

/-- What `Delivery.forYouSelect` puts in the feed. The empty list stands for a
panic, which `chosen_total` rules out. -/
def chosen (w : Wiring) (q : Entry.Query) (xs : List Entry.Item) : List Delivery.Item :=
  ((Delivery.forYouSelect (selectorQuery w q (views w xs)) (views w xs)).map (·.items)).getD []

/-- The `position` that each insertion writes. Posts and ads count blended items.
A frame counts everything above it but the survey, which goes in last. -/
def place (carousel : Nat) : Nat → Nat → List Entry.Item → List FeedItem
  | _, _, [] => []
  | organic, above, x :: xs => match x with
    | .post _ | .ad _ => ⟨organic, x⟩ :: place carousel (organic + 1) (above + 1) xs
    | .whoToFollow _ => ⟨6, x⟩ :: place carousel organic (above + 1) xs
    | .carousel _ => ⟨carousel, x⟩ :: place carousel organic (above + 1) xs
    | .frame _ => ⟨above, x⟩ :: place carousel organic (above + 1) xs
    | .survey => ⟨12, x⟩ :: place carousel organic above xs
    | .prompt _ | .pushToHome _ | .unset => ⟨0, x⟩ :: place carousel organic (above + 1) xs

/-- **`BlenderSelector` on wire items**: `Delivery.forYouSelect` decides, and each
chosen item is a wire item from the input. -/
def blend (w : Wiring) (q : Entry.Query) (xs : List FeedItem) : List FeedItem :=
  let items := xs.map (·.item)
  place (w.carouselPosition q) 0 0 (pull (view w) (chosen w q items) (pool items))

theorem place_items (c : Nat) (xs : List Entry.Item) : ∀ o a, (place c o a xs).map (·.item) = xs := by
  induction xs with
  | nil => intros; rfl
  | cons x xs ih => intro o a; cases x <;> simp [place, ih]

theorem chosen_total (w : Wiring) (q : Entry.Query) (xs : List Entry.Item) :
    ∃ s, Delivery.forYouSelect (selectorQuery w q (views w xs)) (views w xs) = some s ∧
      chosen w q xs = s.items ∧ SubBag s.items (views w xs) := by
  obtain ⟨s, e, h⟩ := select_bag (selectorQuery w q (views w xs)) (views w xs)
  exact ⟨s, e, by rw [chosen, e]; rfl, h⟩

theorem blend_items (w : Wiring) (q : Entry.Query) (xs : List FeedItem) :
    (blend w q xs).map (·.item) =
      pull (view w) (chosen w q (xs.map (·.item))) (pool (xs.map (·.item))) := place_items ..

/-- The blender adds, repeats and edits nothing. This holds for all kinds of item. -/
theorem blend_bag (w : Wiring) (q : Entry.Query) (xs : List FeedItem) :
    SubBag ((blend w q xs).map (·.item)) (xs.map (·.item)) := by
  rw [blend_items]
  exact (pull_bag ..).trans (.of_perm (pool_perm _))

/-- **The assumption in `RequestFlow.Stages`, proved for this blender.** -/
theorem blend_selects (w : Wiring) (q : Entry.Query) (xs : List FeedItem) :
    ∃ rest, (postItems (blend w q xs) ++ rest).Perm (postItems xs) := by
  obtain ⟨r, h⟩ := blend_bag w q xs
  refine ⟨r.filter fun i => !(posts i).isEmpty, ?_⟩
  have := h.filter fun i => !(posts i).isEmpty
  rwa [List.filter_append] at this

/-- **Nothing is lost on the way back.** Item by item, the wire feed looks like
the feed that `Delivery.lean` proves its results about. -/
theorem blend_view (w : Wiring) (q : Entry.Query) (xs : List FeedItem) :
    (blend w q xs).map (fun x => view w x.item) = (chosen w q (xs.map (·.item))).map some := by
  obtain ⟨s, -, e, h⟩ := chosen_total w q (xs.map (·.item))
  have := pull_view (view w) (chosen w q (xs.map (·.item))) (pool (xs.map (·.item)))
    (by rw [e]; exact h.trans (.of_perm ((pool_perm _).filterMap _).symm))
  rw [← this, ← blend_items, List.map_map]
  rfl

/-- If no two input items look alike, this is the only such feed. -/
theorem blend_only {w : Wiring} {q : Entry.Query} {xs : List FeedItem} {ys : List Entry.Item}
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, view w a.item = view w b.item → a.item = b.item)
    (from_input : ∀ y ∈ ys, y ∈ xs.map (·.item))
    (looks : ys.map (view w) = (chosen w q (xs.map (·.item))).map some) :
    ys = (blend w q xs).map (·.item) := by
  obtain ⟨s, -, e, h⟩ := chosen_total w q (xs.map (·.item))
  have mem {i} : i ∈ pool (xs.map (·.item)) ↔ i ∈ xs.map (·.item) := (pool_perm _).mem_iff
  rw [blend_items]
  refine pull_unique (fun a ha b hb k => ?_) (fun y hy => mem.2 (from_input y hy)) looks
    (by rw [e]; exact h.trans (.of_perm ((pool_perm _).filterMap _).symm))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem.1 ha)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem.1 hb)
  exact apart x hx y hy k

/-! ### Kinds of item -/

def isPush : Entry.Item → Bool | .pushToHome _ => true | _ => false
def isFrame : Entry.Item → Bool | .frame _ => true | _ => false
def isSurvey : Entry.Item → Bool | .survey => true | _ => false
/-- Who To Follow and the video carousel share one place in the feed. -/
def isRow : Entry.Item → Bool | .whoToFollow _ | .carousel _ => true | _ => false

def viewIs (k : Delivery.Item → Bool) (o : Option Delivery.Item) : Bool := o.any k

theorem kind_views (w : Wiring) (i : Entry.Item) :
    isPush i = viewIs (fun | .push _ => true | _ => false) (view w i) ∧
    isFrame i = viewIs (fun | .frame .. => true | _ => false) (view w i) ∧
    isSurvey i = viewIs (fun | .survey _ => true | _ => false) (view w i) ∧
    isRow i = viewIs (fun | .wtf _ | .carousel _ => true | _ => false) (view w i) := by
  cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem count_view {w : Wiring} {q : Entry.Query} {xs : List FeedItem} (p : Entry.Item → Bool)
    (k : Delivery.Item → Bool) (h : ∀ i, p i = viewIs k (view w i)) :
    ((blend w q xs).map (·.item)).countP p = (chosen w q (xs.map (·.item))).countP k := by
  have e : ((blend w q xs).map (·.item)).countP p =
      ((blend w q xs).map fun x => view w x.item).countP (viewIs k) := by
    rw [List.countP_map, List.countP_map]
    exact List.countP_congr fun x _ => by simp [h]
  rw [e, blend_view, List.countP_map]
  rfl

theorem opt_count {α β : Type} (f : α → β) (k : β → Bool) (o : Option α) :
    ((o.map f).toList).countP k ≤ 1 :=
  Nat.le_trans List.countP_le_length (by cases o <;> simp)

theorem map_count {α β : Type} (f : α → β) (k : β → Bool) (h : ∀ a, k (f a) = false) (xs : List α) :
    (xs.map f).countP k = 0 := by
  rw [List.countP_map]; exact List.countP_eq_zero.2 fun a _ => by simp [h]

theorem opt_zero {α β : Type} (f : α → β) (k : β → Bool) (h : ∀ a, k (f a) = false) (o : Option α) :
    ((o.map f).toList).countP k = 0 := by cases o <;> simp [h]

/-- One pushed post, one survey, one of the two rows and eight frames at most. -/
theorem blend_modules (w : Wiring) (q : Entry.Query) (xs : List FeedItem) :
    let out := (blend w q xs).map (·.item)
    out.countP isPush ≤ 1 ∧ out.countP isFrame ≤ 8 ∧ out.countP isSurvey ≤ 1 ∧ out.countP isRow ≤ 1 := by
  intro out
  rw [show out = (blend w q xs).map (·.item) from rfl, count_view _ _ fun i => (kind_views w i).1,
    count_view _ _ fun i => (kind_views w i).2.1, count_view _ _ fun i => (kind_views w i).2.2.1,
    count_view _ _ fun i => (kind_views w i).2.2.2]
  obtain ⟨s, e, c, -⟩ := chosen_total w q (xs.map (·.item))
  rw [c]
  generalize views w (xs.map (·.item)) = vs at e
  generalize selectorQuery w q vs = fq at e
  cases ads : fq.adsOnly with
  | true =>
    simp only [Delivery.forYouSelect, ads, ite_true, Option.some.injEq] at e
    rw [← e]
    simp only [Delivery.selectAdsOnly]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [map_count _ _ fun _ => rfl] <;> omega
  | false =>
    obtain ⟨out, drops, run, organic, -⟩ :=
      Delivery.blender_total fq.blender (Delivery.postsOf vs) (Delivery.adsOf vs)
    simp only [Delivery.forYouSelect, ads, Bool.false_eq_true, ite_false, run, Option.map_some,
      Option.some.injEq] at e
    rw [← e]
    obtain ⟨len, perm⟩ := addModules_perm fq.carouselPosition (Delivery.modulesOf vs) out
    have none (k : Delivery.Item → Bool) (hp : ∀ p, k (.post p) = false) (ha : ∀ a, k (.ad a) = false) :
        out.countP k = 0 := List.countP_eq_zero.2 fun x hx => by
      rcases organic x hx with ⟨p, rfl⟩ | ⟨a, rfl⟩ <;> simp [hp, ha]
    have frames : (Delivery.planFrames (Delivery.modulesOf vs).frames len).length ≤ 8 :=
      List.length_take_le _ _
    have row : ((if (Delivery.modulesOf vs).wtf.isEmpty then
        (Delivery.modulesOf vs).carousel.map Delivery.Item.carousel else Option.none).toList).length +
        ((Delivery.modulesOf vs).wtf.head?.map Delivery.Item.wtf).toList.length ≤ 1 := by
      cases (Delivery.modulesOf vs).wtf <;> cases (Delivery.modulesOf vs).carousel <;> simp
    have row2 (k : Delivery.Item → Bool) (h : ∀ v, k (.carousel v) = false) :
        ((if (Delivery.modulesOf vs).wtf.isEmpty then
          (Delivery.modulesOf vs).carousel.map Delivery.Item.carousel else Option.none).toList).countP k = 0 := by
      split
      · exact opt_zero _ _ h _
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [perm.countP_eq, List.countP_append, none _ (fun _ => rfl) fun _ => rfl] <;>
      simp only [inserted, List.countP_append]
    · rw [map_count _ _ fun _ => rfl, map_count _ _ fun _ => rfl, opt_zero Delivery.Item.wtf _ fun _ => rfl,
        opt_zero Delivery.Item.survey _ fun _ => rfl, row2 _ fun _ => rfl]
      have := opt_count Delivery.Item.push (fun | .push _ => true | _ => false) (Delivery.modulesOf vs).push
      omega
    · rw [map_count _ _ fun _ => rfl, opt_zero Delivery.Item.wtf _ fun _ => rfl, opt_zero Delivery.Item.push _ fun _ => rfl,
        opt_zero Delivery.Item.survey _ fun _ => rfl, row2 _ fun _ => rfl]
      have := List.countP_le_length (p := fun | .frame .. => true | _ => false)
        (l := (Delivery.planFrames (Delivery.modulesOf vs).frames len).map
          fun x => Delivery.Item.frame x.2.1 x.2.2)
      rw [List.length_map] at this
      omega
    · rw [map_count _ _ fun _ => rfl, map_count _ _ fun _ => rfl, opt_zero Delivery.Item.wtf _ fun _ => rfl,
        opt_zero Delivery.Item.push _ fun _ => rfl, row2 _ fun _ => rfl]
      have := opt_count Delivery.Item.survey (fun | .survey _ => true | _ => false) (Delivery.modulesOf vs).survey
      omega
    · rw [map_count _ _ fun _ => rfl, map_count _ _ fun _ => rfl, opt_zero Delivery.Item.push _ fun _ => rfl,
        opt_zero Delivery.Item.survey _ fun _ => rfl]
      have a := List.countP_le_length (p := fun | .wtf _ | .carousel _ => true | _ => false)
        (l := (if (Delivery.modulesOf vs).wtf.isEmpty then
          (Delivery.modulesOf vs).carousel.map Delivery.Item.carousel else Option.none).toList)
      have b := List.countP_le_length (p := fun | .wtf _ | .carousel _ => true | _ => false)
        (l := ((Delivery.modulesOf vs).wtf.head?.map Delivery.Item.wtf).toList)
      omega

/-- In ads-only mode the feed is every ad, in input order, and nothing else. -/
theorem blend_ads_only {w : Wiring} {q : Entry.Query}
    (on : (w.base.settings q.switchInputs).adsOnly = true) (xs : List FeedItem) :
    (blend w q xs).map (fun x => view w x.item) =
      ((Delivery.adsOf (views w (xs.map (·.item)))).map Delivery.Item.ad).map some := by
  rw [blend_view, chosen, Delivery.forYouSelect]
  simp only [selectorQuery, on, ite_true]
  rfl

/-! ## 5. The whole pipeline -/

/-- X's scorers and top-50 selection with X's blender. No contract is left open. -/
def stages (w : Wiring) (s : FilterComposition.Services) : Stages :=
  RequestFlow.published s (blend w) (blend_selects w)

/-- `AdAdjacentServedFilter` writes new positions if it moved or dropped anything. -/
def reposition (before after : List FeedItem) : List FeedItem :=
  if after.map (·.item) = before.map (·.item) then after
  else after.zipIdx.map fun x => { x.1 with position := x.2 }

/-- for_you_candidate_pipeline.rs with every stage filled in. It is
`RequestFlow.Connected` with this blender and with the served filter's new
positions, which `Connected` leaves out. -/
def Composed (w : Wiring) (s : FilterComposition.Services) (a : Answers) : Entry.Pipeline :=
  fun q0 out =>
    let q := outerQuery w.config a q0
    out.query = q ∧ out.trace = a.trace ∧ ∃ kept shown,
      Runs (facts w.config) XFilters.forYouPre (feedQuery w.config q)
        (feedItems w.config (stages w s) a q) kept ∧
      Runs (facts w.config) XFilters.forYouPost (feedQuery w.config q) (blend w q kept) shown ∧
      out.selected = (reposition (blend w q kept) shown).take feedSize

theorem reposition_items (xs ys : List FeedItem) :
    (reposition xs ys).map (·.item) = ys.map (·.item) := by
  unfold reposition
  split
  · rfl
  · rw [List.map_map]
    have : ((fun x : FeedItem => x.item) ∘ fun x : FeedItem × Nat => { x.1 with position := x.2 }) =
        (fun x : FeedItem => x.item) ∘ Prod.fst := rfl
    rw [this, ← List.map_map, List.zipIdx_map_fst]

theorem composed_connected {w : Wiring} {s : FilterComposition.Services} {a : Answers}
    {q0 : Entry.Query} {out : Entry.PipelineOutput} (h : Composed w s a q0 out) :
    ∃ o, RequestFlow.Connected w.config (stages w s) a q0 o ∧ out.query = o.query ∧
      out.trace = o.trace ∧ out.selected.map (·.item) = o.selected.map (·.item) := by
  obtain ⟨h1, h2, kept, shown, h3, h4, h5⟩ := h
  refine ⟨⟨_, _, _⟩, ⟨rfl, rfl, kept, shown, h3, h4, rfl⟩, h1, h2, ?_⟩
  rw [h5, List.map_take, reposition_items, List.map_take]

/-- A run of feed filters, picking wire items by the facts that the filters see. -/
def filtered (w : Wiring) (fs : List XFilters.FeedFilter) (q : FQuery) (xs : List FeedItem) :
    List FeedItem :=
  pull (fun x => some (facts w.config x)) (XFilters.survivors fs q (xs.map (facts w.config))) xs

/-- The For You pipeline from the fetched items to the selected ones. -/
def select (w : Wiring) (q : Entry.Query) (fetched : List FeedItem) : List FeedItem :=
  let blended := blend w q (filtered w XFilters.forYouPre (feedQuery w.config q) fetched)
  (reposition blended (filtered w XFilters.forYouPost (feedQuery w.config q) blended)).take feedSize

/-- The pipeline as a function. `Composed` also allows results in which items with
equal facts trade places. -/
def compose (w : Wiring) (s : FilterComposition.Services) (a : Answers) (q0 : Entry.Query) :
    Entry.PipelineOutput :=
  let q := outerQuery w.config a q0
  { query := q, trace := a.trace, selected := select w q (feedItems w.config (stages w s) a q) }

theorem filtered_runs {w : Wiring} {fs : List XFilters.FeedFilter} (q : FQuery) (xs : List FeedItem)
    (h : ∀ f ∈ fs, XFilters.Conserves id f) : Runs (facts w.config) fs q xs (filtered w fs q xs) := by
  have p := XFilters.runner_conserves id fs q (xs.map (facts w.config)) h
  rw [List.map_id, List.map_id] at p
  refine ⟨?_, pull_bag ..⟩
  have := pull_view (fun x => some (facts w.config x))
    (XFilters.survivors fs q (xs.map (facts w.config))) xs
    (by rw [show xs.filterMap (fun x => some (facts w.config x)) = xs.map (facts w.config) from
          congrFun List.filterMap_eq_map' xs]; exact ⟨_, p⟩)
  have := congrArg (List.filterMap id) this
  simpa [filtered, List.filterMap_map, Function.comp_def] using this

theorem compose_composed (w : Wiring) (s : FilterComposition.Services) (a : Answers) (q0 : Entry.Query) :
    Composed w s a q0 (compose w s a q0) :=
  ⟨rfl, rfl, _, _, filtered_runs _ _ fun f hf => XFilters.feed_conserves f (by simp [hf]),
    filtered_runs _ _ fun f hf => XFilters.feed_conserves f (by simp [hf]), rfl⟩

/-! ### Positions are the only difference, and nothing later reads them -/

/-- Equal feeds, up to `position`. -/
def SameFeed (f g : Entry.Feed) : Prop :=
  f.items.map (·.item) = g.items.map (·.item) ∧ f.trace = g.trace

theorem attachCards_items (reply : Nat → Entry.Outcome (Option String)) :
    ∀ (xs ys : List FeedItem) (i : Nat), xs.map (·.item) = ys.map (·.item) →
      (Entry.attachCards reply i xs).map (·.item) = (Entry.attachCards reply i ys).map (·.item)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | x :: xs, y :: ys, i, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [Entry.attachCards, List.map_cons, attachCards_items reply xs ys (i + 1) h.2, List.cons.injEq,
      and_true]
    have : Entry.cardFor reply i x = Entry.cardFor reply i y := by simp only [Entry.cardFor, h.1]
    rw [this]
    obtain ⟨p, xi⟩ := x
    obtain ⟨r, yi⟩ := y
    obtain rfl : xi = yi := h.1
    unfold Entry.attach
    cases Entry.cardFor reply i ⟨r, xi⟩ <;> cases xi <;> rfl

theorem insertCards_items (reply : Nat → Entry.Outcome (Option String)) :
    ∀ (xs ys : List FeedItem) (i n : Nat), xs.map (·.item) = ys.map (·.item) →
      (Entry.insertCards reply i n xs).map (·.item) = (Entry.insertCards reply i n ys).map (·.item)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  | x :: xs, y :: ys, i, n, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have : Entry.cardFor reply i x = Entry.cardFor reply i y := by simp only [Entry.cardFor, h.1]
    unfold Entry.insertCards
    rw [this]
    split <;> simp only [List.map_cons, h.1, insertCards_items reply xs ys _ _ h.2]

theorem finish_same {client : Entry.Client} {o p : Entry.PipelineOutput}
    (hq : o.query = p.query) (ht : o.trace = p.trace)
    (hs : o.selected.map (·.item) = p.selected.map (·.item)) (t : Entry.Outcome (Option String))
    (c : Nat → Entry.Outcome (Option String)) :
    SameFeed (Entry.finish client o t c) (Entry.finish client p t c) := by
  have cards : (if Entry.headsShown p.query then Entry.addCards p.query.switches c o.selected
      else o.selected).map (·.item) = (if Entry.headsShown p.query then
        Entry.addCards p.query.switches c p.selected else p.selected).map (·.item) := by
    split
    · unfold Entry.addCards
      split
      · exact attachCards_items c _ _ 0 hs
      · exact insertCards_items c _ _ 0 0 hs
    · exact hs
  constructor
  · simp only [Entry.finish, hq, ht]
    split <;> simp only [List.map_cons, cards]
  · simp only [Entry.finish, hq, ht]

theorem feed_connected {w : Wiring} {s : FilterComposition.Services} {a : Answers}
    {client : Entry.Client} {calls : Entry.Calls} {q : Entry.Query} {feed : Entry.Feed}
    (h : Entry.FeedFor client (Composed w s a) calls q feed) :
    ∃ g, Entry.FeedFor client (RequestFlow.Connected w.config (stages w s) a) calls q g ∧
      SameFeed feed g := by
  unfold Entry.FeedFor at h
  by_cases ht : q.userId ∈ Entry.testUsers
  · exact ⟨feed, by rw [Entry.FeedFor, ite_eq_left ht]; rwa [ite_eq_left ht] at h, rfl, rfl⟩
  · rw [ite_eq_right ht] at h
    obtain ⟨out, hp, t, c, h1, h2, rfl⟩ := h
    obtain ⟨o, ho, k1, k2, k3⟩ := composed_connected hp
    refine ⟨Entry.finish client o t c, ?_, finish_same k1 k2 k3 t c⟩
    rw [Entry.FeedFor, ite_eq_right ht]
    refine ⟨o, ho, t, c, fun k => h1 ?_, h2, rfl⟩
    rw [Entry.requestsTraceFrame, k1, k2]; exact k

/-- What a composed response shows is what `RequestFlow.lean` reasons about. -/
theorem serves_connected {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ feed', Entry.Serves env client (RequestFlow.Connected w.config (stages w s) a) e r calls
      (.ok feed') ∧ SameFeed feed feed' := by
  obtain ⟨x, ha, h⟩ := h
  cases x with
  | error _ => cases h
  | ok q =>
    obtain ⟨f, hf, h⟩ := h
    cases h
    obtain ⟨g, hg, same⟩ := feed_connected hf
    exact ⟨g, ⟨_, ha, g, hg, rfl⟩, same⟩

/-- The timelines are equal, because a timeline does not read positions. -/
theorem timeline_connected {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {nowId : Int} {serializes : Entry.Timeline → Bool} {e : Entry.Endpoint}
    {r : Entry.Request} {calls : Entry.Calls} {t : Entry.Timeline}
    (h : Entry.ServesUrt env client nowId serializes (Composed w s a) e r calls (.ok t)) :
    Entry.ServesUrt env client nowId serializes (RequestFlow.Connected w.config (stages w s) a) e r
      calls (.ok t) := by
  obtain ⟨x, ha, h⟩ := h
  refine ⟨x, ha, ?_⟩
  cases x with
  | error _ => exact h
  | ok q =>
    obtain ⟨feed, hf, h⟩ := h
    obtain ⟨g, hg, same⟩ := feed_connected hf
    refine ⟨g, hg, ?_⟩
    rw [Entry.positions_ignored client nowId .home (Entry.forYouInput client q) same.1] at h
    exact h

/-! ## 6. Neighbours in the finished feed -/

/-- Every two neighbouring items satisfy `ok`. -/
def Linked {α : Type} (ok : α → α → Bool) : List α → Prop
  | a :: b :: xs => ok a b = true ∧ Linked ok (b :: xs)
  | _ => True

section
variable {α β : Type} {ok : α → α → Bool}

theorem Linked.tail {a : α} {xs : List α} (h : Linked ok (a :: xs)) : Linked ok xs := by
  cases xs with
  | nil => trivial
  | cons b xs => exact h.2

theorem Linked.cons {a : α} {xs : List α} (h : ∀ b ∈ xs.head?, ok a b = true) (t : Linked ok xs) :
    Linked ok (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons b xs => exact ⟨h b rfl, t⟩

theorem linked_split {a : α} (l r : List α) :
    Linked ok (l ++ a :: r) ↔ Linked ok (l ++ [a]) ∧ Linked ok (a :: r) := by
  induction l with
  | nil => simp [Linked]
  | cons x l ih => cases l with
    | nil => cases r <;> simp [Linked]
    | cons y l => simp only [List.cons_append, Linked] at ih ⊢; rw [ih, and_assoc]

theorem Linked.append_left {l r : List α} (h : Linked ok (l ++ r)) : Linked ok l := by
  induction l with
  | nil => trivial
  | cons x l ih => cases l with
    | nil => trivial
    | cons y l => exact ⟨h.1, ih h.2⟩

theorem Linked.append_right {l r : List α} (h : Linked ok (l ++ r)) : Linked ok r := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih h.tail

theorem Linked.pair {l r : List α} {a b : α} (h : Linked ok (l ++ a :: b :: r)) : ok a b = true :=
  h.append_right.1

theorem Linked.of_pairs : ∀ {xs : List α}, (∀ l r a b, xs = l ++ a :: b :: r → ok a b = true) → Linked ok xs
  | [], _ | [_], _ => trivial
  | a :: b :: xs, h => ⟨h [] xs a b rfl, .of_pairs fun l r c d e => h (a :: l) r c d (by rw [e]; rfl)⟩

theorem linked_reverse (sym : ∀ a b, ok a b = ok b a) (xs : List α) :
    Linked ok xs.reverse ↔ Linked ok xs := by
  have one : ∀ ys : List α, Linked ok ys → Linked ok ys.reverse := by
    intro ys
    induction ys with
    | nil => exact id
    | cons a ys ih =>
      intro h
      rw [List.reverse_cons]
      cases ys with
      | nil => trivial
      | cons b ys =>
        rw [List.reverse_cons, List.append_assoc]
        refine (linked_split _ _).2 ⟨?_, by rw [sym]; exact h.1, trivial⟩
        rw [← List.reverse_cons]; exact ih h.tail
  exact ⟨fun h => by simpa using one _ h, one xs⟩

theorem linked_map (f : β → α) (xs : List β) :
    Linked ok (xs.map f) ↔ Linked (fun a b => ok (f a) (f b)) xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons a xs ih => cases xs with
    | nil => exact Iff.rfl
    | cons b xs => simp only [List.map_cons, Linked] at ih ⊢; rw [ih]
end

/-- An ad fits the post beside it, and does not touch another ad. -/
def beside (w : Wiring) : XFilters.Item → XFilters.Item → Bool
  | .ad a, .post p | .post p, .ad a => fits w a p
  | .ad _, .ad _ => false
  | _, _ => true

theorem beside_sym (w : Wiring) (a b : XFilters.Item) : beside w a b = beside w b a := by
  cases a <;> cases b <;> rfl

theorem beside_free (w : Wiring) {a b : XFilters.Item} (ha : a.isAd = false) (hb : b.isAd = false) :
    beside w a b = true := by
  cases a <;> cases b <;> simp_all [beside, XFilters.Item.isAd]

/-- `Delivery.Clean` on the blender's items gives the same rule on wire items. -/
theorem clean_linked (w : Wiring) : ∀ (xs : List Entry.Item) (ds : List Delivery.Item),
    xs.map (view w) = ds.map some → Delivery.Clean Delivery.fitsBeside ds →
    Linked (beside w) (xs.map fun i => facts w.config ⟨0, i⟩)
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | _ :: _ :: _, [], h, _ | _ :: _ :: _, [_], h, _ => by simp at h
  | x :: y :: xs, d :: e :: ds, h, c => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hx, hy, ht⟩ := h
    simp only [Delivery.Clean, Delivery.tally] at c
    refine ⟨?_, clean_linked w (y :: xs) (e :: ds) (by simp [hy, ht]) (by
      simp only [Delivery.Clean]; omega)⟩
    have b : Delivery.bad Delivery.fitsBeside d e = 0 := by omega
    have ap (a : String) (p : Entry.Post) (k : Delivery.fitsBeside (adView w a) (postView w p) = true) :
        fits w (w.base.ad a) (postFacts p) = true := by rw [← compatible_agrees]; exact k
    cases x <;> simp only [view, Option.some.injEq, reduceCtorEq] at hx <;> cases y <;>
      simp only [view, Option.some.injEq, reduceCtorEq] at hy <;> subst hx <;> subst hy <;>
      first
      | rfl
      | exact ap _ _ (by simpa [Delivery.bad] using b)
      | simp [Delivery.bad] at b

theorem neighbour_fits {w : Wiring} {q : FQuery} (hq : q.x.adKeyword = w.config.ext.adKeyword)
    {a : XFilters.Ad} {p : XFilters.FPost} (h : XFilters.neighbourOk q a p = true) :
    fits w a p = true := by
  simp only [XFilters.neighbourOk, XFilters.FPost.avoid, hq] at h
  unfold fits
  cases hv : p.verdict <;> simp_all

/-! ### `AdAdjacentServedFilter` keeps the rule -/

theorem pick_linked {w : Wiring} {ok : XFilters.FPost → Bool} (xs : List XFilters.Item) :
    ∀ (prev : XFilters.Item) (p : XFilters.FPost) (ys : List XFilters.Item),
      XFilters.pick ok prev xs = some (p, ys) → Linked (beside w) (prev :: xs) →
      Linked (beside w) (prev :: ys) := by
  induction xs with
  | nil => intro _ _ _ h; simp [XFilters.pick] at h
  | cons x xs ih =>
    intro prev p ys h l
    have later (h : (XFilters.pick ok x xs).map (fun r => (r.1, x :: r.2)) = some (p, ys)) :
        Linked (beside w) (prev :: ys) := by
      obtain ⟨⟨p', ys'⟩, h', e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ⟨l.1, ih x p' ys' h' l.2⟩
    unfold XFilters.pick at h
    cases x with
    | ad a => exact later h
    | other n => exact later h
    | post r =>
      by_cases c : (!prev.isAd && !xs.head?.any XFilters.Item.isAd && ok r) = true
      · simp only [c, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
        refine .cons (fun b hb => beside_free w c.1.1 ?_) l.tail.tail
        have := c.1.2
        rw [Option.mem_def] at hb
        rw [hb] at this; exact this
      · simp only [c, Bool.false_eq_true, ite_false] at h
        exact later h

theorem pick_beyond_linked {w : Wiring} {ok : XFilters.FPost → Bool} {xs ys : List XFilters.Item}
    {p : XFilters.FPost} (h : XFilters.pickBeyond ok xs = some (p, ys)) (l : Linked (beside w) xs) :
    Linked (beside w) ys ∧ ys.head? = xs.head? := by
  cases xs with
  | nil => simp [XFilters.pickBeyond] at h
  | cons x xs =>
    obtain ⟨⟨p', ys'⟩, h', e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨pick_linked xs x _ _ h' l, rfl⟩

theorem zipper_linked (w : Wiring) (z : XFilters.Zipper) : Linked (beside w) z.items ↔
    Linked (beside w) (.ad z.ad :: z.up) ∧ Linked (beside w) (.ad z.ad :: z.down) := by
  rw [XFilters.Zipper.items, linked_split, ← List.reverse_cons, linked_reverse (beside_sym w)]

theorem beside_ad {w : Wiring} {a : XFilters.Ad} {xs : List XFilters.Item}
    (h : Linked (beside w) (.ad a :: xs)) : ∀ b ∈ xs.head?, b.isAd = false := by
  intro b hb
  cases xs with
  | nil => cases hb
  | cons c xs =>
    cases hb
    have := h.1
    cases b <;> first | rfl | cases this

/-- One pass of the filter's loop, whichever ad and side it takes. -/
theorem settle_step_linked {w : Wiring} {q : FQuery} (hq : q.x.adKeyword = w.config.ext.adKeyword)
    {xs ys : List XFilters.Item} {d : Option XFilters.Ad} (h : XFilters.settleStep q xs = some (ys, d))
    (l : Linked (beside w) xs) : Linked (beside w) ys := by
  obtain ⟨⟨z, side⟩, hf, h⟩ := Option.map_eq_some_iff.mp h
  have e := (XFilters.find_served_some q xs [] z side hf).1
  rw [List.reverse_nil, List.nil_append] at e
  rw [← e, zipper_linked] at l
  obtain ⟨lu, ld⟩ := l
  have insert {p : XFilters.FPost} {us : List XFilters.Item} (ok : XFilters.neighbourOk q z.ad p = true)
      (k : Linked (beside w) us) (hd : ∀ b ∈ us.head?, b.isAd = false) :
      Linked (beside w) (.ad z.ad :: .post p :: us) :=
    ⟨neighbour_fits hq ok, .cons (fun b hb => beside_free w rfl (hd b hb)) k⟩
  have same {us vs : List XFilters.Item} (k : Linked (beside w) vs) (hh : vs.head? = us.head?)
      (lu : Linked (beside w) (.ad z.ad :: us)) : Linked (beside w) (.ad z.ad :: vs) := by
    refine .cons (fun b hb => ?_) k
    rw [hh] at hb
    cases us with
    | nil => cases hb
    | cons c us => cases hb; exact lu.1
  have left {p us} (h : XFilters.pickBeyond (XFilters.neighbourOk q z.ad) z.up = some (p, us)) :=
    And.intro (pick_beyond_linked h lu.tail) (XFilters.pick_beyond_spec q _ _ _ _ h).2.2.1
  have right {p us} (h : XFilters.pickBeyond (XFilters.neighbourOk q z.ad) z.down = some (p, us)) :=
    And.intro (pick_beyond_linked h ld.tail) (XFilters.pick_beyond_spec q _ _ _ _ h).2.2.1
  have gone : Linked (beside w) (z.up.reverse ++ z.down) := by
    cases hu : z.up with
    | nil => exact ld.tail
    | cons u us =>
      rw [List.reverse_cons, List.append_assoc]
      rw [hu] at lu
      refine (linked_split _ _).2 ⟨?_, ?_⟩
      · rw [← List.reverse_cons, linked_reverse (beside_sym w)]; exact lu.tail
      · exact .cons (fun b hb => beside_free w (beside_ad lu u rfl) (beside_ad ld b hb)) ld.tail
  simp only at h
  cases hl : XFilters.pickBeyond (XFilters.neighbourOk q z.ad) z.up with
  | none =>
    cases hr : XFilters.pickBeyond (XFilters.neighbourOk q z.ad) z.down with
    | none => cases side <;> simp [hl, hr] at h <;> rw [← h.1] <;> exact gone
    | some r =>
      obtain ⟨p, ds⟩ := r
      obtain ⟨⟨k1, k2⟩, k3⟩ := right hr
      cases side <;> simp [hl, hr] at h <;> rw [← h.1, zipper_linked]
      · exact ⟨insert k3 lu.tail (beside_ad lu), same k1 k2 ld⟩
      · exact ⟨lu, insert k3 k1 (by rw [k2]; exact beside_ad ld)⟩
  | some r =>
    obtain ⟨p, us⟩ := r
    obtain ⟨⟨k1, k2⟩, k3⟩ := left hl
    cases side with
    | above =>
      simp [hl] at h
      rw [← h.1, zipper_linked]
      exact ⟨insert k3 k1 (by rw [k2]; exact beside_ad lu), ld⟩
    | below =>
      cases hr : XFilters.pickBeyond (XFilters.neighbourOk q z.ad) z.down with
      | none =>
        simp [hl, hr] at h
        rw [← h.1, zipper_linked]
        exact ⟨same k1 k2 lu, insert k3 ld.tail (beside_ad ld)⟩
      | some r =>
        obtain ⟨p', ds⟩ := r
        obtain ⟨⟨m1, m2⟩, m3⟩ := right hr
        simp [hl, hr] at h
        rw [← h.1, zipper_linked]
        exact ⟨lu, insert m3 m1 (by rw [m2]; exact beside_ad ld)⟩

theorem settle_linked {w : Wiring} {q : FQuery} (hq : q.x.adKeyword = w.config.ext.adKeyword) (n : Nat) :
    ∀ xs : List XFilters.Item, Linked (beside w) xs → Linked (beside w) (XFilters.settle q n xs).1 := by
  induction n with
  | zero => exact fun _ l => l
  | succ n ih =>
    intro xs l
    unfold XFilters.settle
    split
    · exact l
    · next h => exact ih _ (settle_step_linked hq h l)
    · next h => exact ih _ (settle_step_linked hq h l)

theorem served_filter_linked {w : Wiring} {q : FQuery} (hq : q.x.adKeyword = w.config.ext.adKeyword)
    {xs : List XFilters.Item} (l : Linked (beside w) xs) :
    Linked (beside w) (XFilters.survivors XFilters.forYouPost q xs) := by
  rw [XFilters.forYouPost, XFilters.survivors_cons, XFilters.survivors_nil]
  split
  · show Linked _ (XFilters.adAdjacent q xs).1
    unfold XFilters.adAdjacent
    split
    · exact l
    · have k := settle_linked hq (2 * xs.length) xs l
      dsimp only
      split
      · exact k
      · obtain ⟨a, b, e⟩ := XFilters.trim_infix (XFilters.settle q (2 * xs.length) xs).1
        rw [e] at k
        exact k.append_right.append_left
  · exact l

/-! ## 7. What comes in and what goes out -/

theorem planned_placed {fs : List Delivery.Frame} {len : Nat} {x : Nat × Delivery.Frame}
    (h : x ∈ Delivery.planFrames fs len) : Delivery.placement x.2.1 ≠ none := by
  have h := (List.mergeSort_perm ..).mem_iff.1 (List.mem_of_mem_take h)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨f, -, e⟩ := List.mem_filterMap.1 ((List.mergeSort_perm ..).mem_iff.1 hy)
    split at e
    · next k => cases e; exact fun n => by rw [n] at k; cases k
    · cases e
  · obtain ⟨r, -, h⟩ := List.mem_flatMap.1 h
    split at h
    · next p k =>
      have m := (List.mergeSort_perm ..).mem_iff.1 (List.of_mem_zip h).2
      rw [eq_of_beq (List.mem_filter.1 m).2, k]
      exact Option.some_ne_none p
    · cases h

/-- The server's own two frame routes are not in the catalog, so the blender puts
in none of them. A response frame on those routes is the server's. -/
theorem blend_not_added (w : Wiring) (q : Entry.Query) (xs : List FeedItem) :
    ∀ x ∈ blend w q xs, added x = false := by
  intro x hx
  have v : view w x.item ∈ (chosen w q (xs.map (·.item))).map some := by
    rw [← blend_view]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨pos, item⟩ := x
  cases item with
  | frame f =>
    obtain ⟨d, hd, e⟩ := List.mem_map.1 v
    cases e
    obtain ⟨s, e, c, -⟩ := chosen_total w q (xs.map (·.item))
    rw [c] at hd
    generalize views w (xs.map (·.item)) = vs at e
    generalize selectorQuery w q vs = fq at e
    have placed : Delivery.placement f.route ≠ none := by
      cases ads : fq.adsOnly with
      | true =>
        simp only [Delivery.forYouSelect, ads, ite_true, Option.some.injEq] at e
        rw [← e] at hd
        obtain ⟨_, -, k⟩ := List.mem_map.1 hd
        cases k
      | false =>
        obtain ⟨out, drops, run, organic, -⟩ :=
          Delivery.blender_total fq.blender (Delivery.postsOf vs) (Delivery.adsOf vs)
        simp only [Delivery.forYouSelect, ads, Bool.false_eq_true, ite_false, run, Option.map_some,
          Option.some.injEq] at e
        rw [← e] at hd
        obtain ⟨len, perm⟩ := addModules_perm fq.carouselPosition (Delivery.modulesOf vs) out
        rcases List.mem_append.1 (perm.mem_iff.1 hd) with h | h
        · rcases organic _ h with ⟨_, k⟩ | ⟨_, k⟩ <;> cases k
        · simp only [inserted, List.mem_append, List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at h
          rcases h with ((((⟨_, -, k⟩ | ⟨_, -, k⟩) | h) | ⟨_, -, k⟩) | ⟨y, hy, k⟩) | ⟨_, -, k⟩
          · cases k
          · cases k
          · split at h
            · obtain ⟨_, -, k⟩ := Option.map_eq_some_iff.1 h; cases k
            · cases h
          · cases k
          · have : f.route = y.2.1 := ((Delivery.Item.frame.inj k).1).symm
            rw [this]; exact planned_placed hy
          · cases k
    simp only [added, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> intro r <;> exact placed (by rw [r]; simp [Delivery.placement, Entry.headsRoute, Entry.traceRoute])
  | _ => rfl

/-- Where an item of the feed came from. -/
theorem feed_source {cfg : Config} {st : Stages} {a : Answers} {q : Entry.Query} {x : FeedItem}
    (h : x ∈ feedItems cfg st a q) :
    ((cfg.settings q.switchInputs).adsOnly = false ∧ x ∈ RequestFlow.scoredItems cfg st a q) ∨
    (∃ v p, a.pushed = .ok (some p) ∧ q.pushToHomePostId = some v ∧
      x = { item := .pushToHome { p with tweetId := v } }) ∨
    ∃ e : RequestFlow.Extra, x.item = e.item := by
  obtain ⟨s, -, on, xs, hs, hx⟩ := Retrieval.Pipeline.mem_fetch.1 h
  have other (k : (a.extra s).map (·.map fun e =>
      ({ position := e.1, item := e.2.item } : FeedItem)) = .ok xs) :
      ∃ e : RequestFlow.Extra, x.item = e.item := by
    cases he : a.extra s with
    | error e => rw [he] at k; cases k
    | ok es =>
      rw [he] at k; cases k
      obtain ⟨⟨_, e⟩, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨e, rfl⟩
  cases s with
  | scoredPosts => cases hs; exact .inl ⟨by simpa [RequestFlow.feedSourceOn] using on, hx⟩
  | pushToHome =>
    refine .inr (.inl ?_)
    simp only [RequestFlow.feedAnswer] at hs
    cases hp : a.pushed with
    | error e => rw [hp] at hs; cases hs
    | ok o =>
      rw [hp] at hs; cases hs
      obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (show q.pushToHomePostId.isSome = true from on)
      exact ⟨v, p, congrArg _ (Option.mem_toList.1 hm), hv, by rw [hv]; rfl⟩
  | _ => exact .inr (.inr (other hs))

theorem pre_mem {q : FQuery} {xs : List XFilters.Item} {y : XFilters.Item}
    (h : y ∈ XFilters.survivors XFilters.forYouPre q xs) : y ∈ xs ∧
      (q.p.enableOrganicSameAuthorAdFilter = true →
        y ∈ (XFilters.organicSameAuthorAdFilter.run q xs).1) ∧
      (q.pushToHome.isSome = true → XFilters.notPushed q y = true) := by
  have h2 : ∀ {zs : List XFilters.Item}, y ∈ (if XFilters.pushToHomeDedupFilter.enable q = true then
      (XFilters.pushToHomeDedupFilter.run q zs).1 else zs) →
      y ∈ zs ∧ (q.pushToHome.isSome = true → XFilters.notPushed q y = true) := by
    intro zs h
    split at h
    · exact ⟨(List.mem_filter.1 h).1, fun _ => (List.mem_filter.1 h).2⟩
    · next c => exact ⟨h, fun k => absurd k c⟩
  simp only [XFilters.forYouPre, XFilters.survivors_cons, XFilters.survivors_nil] at h
  obtain ⟨h, p⟩ := h2 h
  split at h
  · exact ⟨(List.mem_filter.1 h).1, fun _ => h, p⟩
  · next c => exact ⟨h, fun k => absurd k c, p⟩

theorem runs_mem {fs : List XFilters.FeedFilter} {cfg : Config} {q : FQuery} {xs ys : List FeedItem}
    (h : Runs (facts cfg) fs q xs ys) {y : FeedItem} (hy : y ∈ ys) :
    y ∈ xs ∧ facts cfg y ∈ XFilters.survivors fs q (xs.map (facts cfg)) := by
  obtain ⟨e, r, p⟩ := h
  exact ⟨p.mem_iff.1 (List.mem_append_left _ hy), e ▸ List.mem_map.2 ⟨y, hy, rfl⟩⟩

/-- One successful response, taken apart. A test user gets an empty one. -/
theorem response_parts {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      (feed = ⟨[], none⟩ ∨ ∃ out t c, Composed w s a q0 out ∧ feed = Entry.finish client out t c) := by
  obtain ⟨x, ha, h⟩ := h
  cases x with
  | error _ => cases h
  | ok q =>
    obtain ⟨f, hf, h⟩ := h
    cases h
    refine ⟨q, ha, ?_⟩
    unfold Entry.FeedFor at hf
    split at hf
    · exact .inl hf
    · obtain ⟨out, hp, t, c, -, -, rfl⟩ := hf
      exact .inr ⟨out, t, c, hp, rfl⟩

/-- An item of the response is a server frame or the finished form of a wire item
that was fetched, kept by the filters and chosen by the blender. -/
theorem item_history {w : Wiring} {s : FilterComposition.Services} {a : Answers} {q0 : Entry.Query}
    {out : Entry.PipelineOutput} (h : Composed w s a q0 out) {client : Entry.Client}
    {t : Entry.Outcome (Option String)} {c : Nat → Entry.Outcome (Option String)} {y : FeedItem}
    (hy : y ∈ (Entry.finish client out t c).items) :
    added y = true ∨ ∃ x ∈ feedItems w.config (stages w s) a (outerQuery w.config a q0),
      (bare y).item = (bare x).item ∧ facts w.config x ∈ XFilters.survivors XFilters.forYouPre
        (feedQuery w.config (outerQuery w.config a q0))
        ((feedItems w.config (stages w s) a (outerQuery w.config a q0)).map (facts w.config)) := by
  obtain ⟨-, -, kept, shown, h1, h2, e⟩ := h
  refine (Entry.finish_extends client out t c).transfer (fun z => ∃ x ∈ feedItems w.config (stages w s) a
    (outerQuery w.config a q0), z.item = (bare x).item ∧ facts w.config x ∈ XFilters.survivors
      XFilters.forYouPre (feedQuery w.config (outerQuery w.config a q0))
      ((feedItems w.config (stages w s) a (outerQuery w.config a q0)).map (facts w.config)))
    (fun x hx => ?_) y hy
  have hi : x.item ∈ (blend w (outerQuery w.config a q0) kept).map (·.item) := by
    have : x.item ∈ out.selected.map (·.item) := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [e, List.map_take, reposition_items, ← List.map_take] at this
    obtain ⟨y, hy, k⟩ := List.mem_map.1 this
    exact List.mem_map.2 ⟨y, (runs_mem h2 (List.mem_of_mem_take hy)).1, k⟩
  obtain ⟨z, hz, k⟩ := List.mem_map.1 ((blend_bag w _ kept).mem hi)
  obtain ⟨m1, m2⟩ := runs_mem h1 hz
  refine ⟨z, m1, ?_, m2⟩
  obtain ⟨p, i⟩ := x
  obtain ⟨p', i'⟩ := z
  obtain rfl : i' = i := k
  cases i' <;> rfl

theorem facts_bare (cfg : Config) {x y : FeedItem} (h : (bare x).item = (bare y).item) :
    facts cfg x = facts cfg y := by
  have b : ∀ z : FeedItem, facts cfg z = facts cfg ⟨0, (bare z).item⟩ := by
    intro ⟨_, i⟩; cases i <;> rfl
  rw [b x, h, ← b y]

/-! ## 8. How many items a response holds -/

/-- The pipeline's part of a response: the server's frames are taken out, both as
rows and on posts. -/
def own (feed : Entry.Feed) : List Entry.Item :=
  ((feed.items.filter (!added ·)).map bare).map (·.item)

theorem countP_bag {α : Type} (p : α → Bool) {xs ys : List α} (h : SubBag xs ys) :
    xs.countP p ≤ ys.countP p := by
  obtain ⟨r, h⟩ := h
  rw [← h.countP_eq, List.countP_append]; omega

theorem selected_bag {w : Wiring} {s : FilterComposition.Services} {a : Answers} {q0 : Entry.Query}
    {out : Entry.PipelineOutput} (h : Composed w s a q0 out) :
    ∃ kept, SubBag kept (feedItems w.config (stages w s) a (outerQuery w.config a q0)) ∧
      SubBag (out.selected.map (·.item)) ((blend w (outerQuery w.config a q0) kept).map (·.item)) := by
  obtain ⟨-, -, kept, shown, ⟨-, fetched⟩, ⟨-, r, p⟩, e⟩ := h
  refine ⟨kept, fetched, ?_⟩
  rw [e, List.map_take, reposition_items]
  exact (SubBag.of_sublist (List.take_sublist ..)).trans (SubBag.map _ ⟨r, p⟩)

theorem own_eq {w : Wiring} {s : FilterComposition.Services} {a : Answers} {q0 : Entry.Query}
    {out : Entry.PipelineOutput} (h : Composed w s a q0 out) (client : Entry.Client)
    (t : Entry.Outcome (Option String)) (c : Nat → Entry.Outcome (Option String)) :
    own (Entry.finish client out t c) = (out.selected.map bare).map (·.item) := by
  rw [own, (Entry.finish_extends client out t c).erase, List.filter_eq_self.2]
  intro x hx
  obtain ⟨kept, -, bag⟩ := selected_bag h
  obtain ⟨y, hy, k⟩ := List.mem_map.1 (bag.mem (List.mem_map.2 ⟨x, hx, rfl⟩))
  have : added x = added y := by simp only [added, k]
  rw [this, blend_not_added w _ kept y hy]; rfl

theorem countP_bare (p : Entry.Item → Bool) (h : ∀ x : FeedItem, p (bare x).item = p x.item)
    (xs : List FeedItem) : ((xs.map bare).map (·.item)).countP p = (xs.map (·.item)).countP p := by
  rw [List.countP_map, List.countP_map, List.countP_map]
  exact List.countP_congr fun x _ => by simp only [Function.comp, h]

/-- **Nothing is made up.** Leave out the server's frames. What remains was
fetched, and is shown no more often than it was fetched. This covers ads, prompts
and all other modules, for every blender. -/
theorem response_fetched {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      SubBag (own feed) (((feedItems w.config (stages w s) a (outerQuery w.config a q0)).map bare).map
        (·.item)) := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, _, .refl _⟩
  · obtain ⟨kept, fetched, bag⟩ := selected_bag hc
    have by_item (xs : List FeedItem) :
        (xs.map bare).map (·.item) = (xs.map (·.item)).map fun i => (bare ⟨0, i⟩).item := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun ⟨_, i⟩ _ => by cases i <;> rfl
    refine ⟨q0, ha, ?_⟩
    rw [own_eq hc, by_item, by_item]
    exact SubBag.map _ (bag.trans ((blend_bag w _ kept).trans (fetched.map _)))

theorem insertCards_length (reply : Nat → Entry.Outcome (Option String)) :
    ∀ (xs : List FeedItem) (i n : Nat), (Entry.insertCards reply i n xs).length ≤
      xs.length + (shownPosts (xs.map (·.item))).length
  | [], _, _ => by simp [Entry.insertCards]
  | x :: xs, i, n => by
    have ih1 := insertCards_length reply xs (i + 1) (n + 1)
    have ih2 := insertCards_length reply xs (i + 1) n
    have step : (shownPosts (xs.map (·.item))).length ≤ (shownPosts ((x :: xs).map (·.item))).length := by
      simp only [shownPosts, List.map_cons, List.filterMap_cons]
      split <;> simp
    unfold Entry.insertCards
    split
    · next k =>
      have : (shownPosts ((x :: xs).map (·.item))).length = (shownPosts (xs.map (·.item))).length + 1 := by
        obtain ⟨p, item⟩ := x
        cases item with
        | post b => simp [shownPosts]
        | _ => simp [Entry.cardFor, Entry.wantsCard] at k
      simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem attachCards_length (reply : Nat → Entry.Outcome (Option String)) :
    ∀ (xs : List FeedItem) (i : Nat), (Entry.attachCards reply i xs).length = xs.length
  | [], _ => rfl
  | x :: xs, i => by simp [Entry.attachCards, attachCards_length reply xs]

theorem finish_length (client : Entry.Client) (out : Entry.PipelineOutput)
    (t : Entry.Outcome (Option String)) (c : Nat → Entry.Outcome (Option String)) :
    (Entry.finish client out t c).items.length ≤ 1 + out.selected.length +
      (if out.query.switches.supplementaryFrame then 0
        else (shownPosts (out.selected.map (·.item))).length) := by
  have cards : (if Entry.headsShown out.query then Entry.addCards out.query.switches c out.selected
      else out.selected).length ≤ out.selected.length +
        (if out.query.switches.supplementaryFrame then 0
          else (shownPosts (out.selected.map (·.item))).length) := by
    split
    · unfold Entry.addCards
      split
      · rw [attachCards_length]; omega
      · exact insertCards_length ..
    · omega
  simp only [Entry.finish]
  split <;> (try rw [List.length_cons]) <;> omega

/-- **How many of each.** Leave out the frames that the server adds. A response
then has at most 48 items. At most 35 are organic posts, all distinct. There is at
most one pushed post, one survey, one Who To Follow row or video carousel, and
eight catalog frames. Ads and prompts have no limit of their own. Server frames
bring the total to 84 at most, or to 49 if cards are attached to posts. -/
theorem response_counts {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      (own feed).length ≤ 48 ∧
      (shownPosts (feed.items.map (·.item))).length ≤ 35 ∧
      (shownPosts (feed.items.map (·.item))).Nodup ∧
      (own feed).countP isPush ≤ 1 ∧ (own feed).countP isRow ≤ 1 ∧
      (own feed).countP isSurvey ≤ 1 ∧ (own feed).countP isFrame ≤ 8 ∧
      feed.items.length ≤ 84 ∧
      (q0.switches.supplementaryFrame = true → feed.items.length ≤ 49) := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, by simp [own, shownPosts]⟩
  · refine ⟨q0, ha, ?_⟩
    obtain ⟨o, ho, k1, -, k3⟩ := composed_connected hc
    have ids := RequestFlow.selected_ids ho
    rw [← k3] at ids
    obtain ⟨kept, -, bag⟩ := selected_bag hc
    obtain ⟨m1, m2, m3, m4⟩ := blend_modules w (outerQuery w.config a q0) kept
    have size : out.selected.length ≤ 48 := by
      obtain ⟨-, -, _, _, -, -, e⟩ := hc
      rw [e]; exact List.length_take_le _ _
    have len := finish_length client out t c
    have sw : out.query.switches = q0.switches := by rw [hc.1]; rfl
    rw [own_eq hc, (Entry.finish_extends client out t c).shownPosts_eq,
      countP_bare isPush fun ⟨_, i⟩ => by cases i <;> rfl, countP_bare isRow fun ⟨_, i⟩ => by cases i <;> rfl,
      countP_bare isSurvey fun ⟨_, i⟩ => by cases i <;> rfl, countP_bare isFrame fun ⟨_, i⟩ => by cases i <;> rfl]
    refine ⟨by simpa using size, ids.1, ids.2, Nat.le_trans (countP_bag _ bag) m1,
      Nat.le_trans (countP_bag _ bag) m4, Nat.le_trans (countP_bag _ bag) m3,
      Nat.le_trans (countP_bag _ bag) m2, ?_, fun on => ?_⟩
    · have : (if out.query.switches.supplementaryFrame then 0
          else (shownPosts (out.selected.map (·.item))).length) ≤ 35 := by
        split
        · omega
        · exact ids.1
      omega
    · rw [sw, ite_eq_left on] at len; omega

/-! ## 9. What sits beside an ad -/

theorem extends_linked {w : Wiring} {ok : XFilters.Item → XFilters.Item → Bool}
    (free : ∀ x, ok (.other 0) x = true ∧ ok x (.other 0) = true) {xs ys : List FeedItem}
    (h : Entry.Extends xs ys) : Linked ok (xs.map (facts w.config)) →
    Linked ok (ys.map (facts w.config)) ∧
      ∀ z, (∀ b ∈ (xs.map (facts w.config)).head?, ok z b = true) →
        ∀ b ∈ (ys.map (facts w.config)).head?, ok z b = true := by
  induction h with
  | nil => exact fun _ => ⟨trivial, fun _ h => h⟩
  | @keep x y xs ys e _ ih =>
    intro l
    have k : facts w.config y = facts w.config x := facts_bare _ (by rw [e])
    obtain ⟨i1, i2⟩ := ih l.tail
    simp only [List.map_cons, k]
    refine ⟨.cons (i2 _ fun b hb => ?_) i1, fun _ h => h⟩
    cases hx : xs.map (facts w.config) with
    | nil => rw [hx] at hb; cases hb
    | cons c cs =>
      rw [hx] at hb; cases hb
      rw [List.map_cons, hx] at l
      exact l.1
  | @insert y xs ys a _ ih =>
    intro l
    have k : facts w.config y = .other 0 := by
      obtain ⟨_, i⟩ := y
      cases i <;> first | rfl | cases a
    simp only [List.map_cons, k]
    refine ⟨.cons (fun b _ => (free b).1) (ih l).1, fun z _ b hb => ?_⟩
    cases hb
    exact (free z).2

/-- A rule about neighbours that holds after the served filter holds in the response. -/
theorem response_linked {w : Wiring} {s : FilterComposition.Services} {a : Answers} {q0 : Entry.Query}
    {out : Entry.PipelineOutput} {ok : XFilters.Item → XFilters.Item → Bool}
    (free : ∀ x, ok (.other 0) x = true ∧ ok x (.other 0) = true) (h : Composed w s a q0 out)
    (rule : ∀ kept, Linked ok (XFilters.survivors XFilters.forYouPost
      (feedQuery w.config (outerQuery w.config a q0))
      ((blend w (outerQuery w.config a q0) kept).map (facts w.config))))
    (client : Entry.Client) (t : Entry.Outcome (Option String)) (c : Nat → Entry.Outcome (Option String)) :
    Linked ok ((Entry.finish client out t c).items.map (facts w.config)) := by
  refine (extends_linked free (Entry.finish_extends client out t c) ?_).1
  obtain ⟨-, -, kept, shown, -, ⟨e1, -⟩, e⟩ := h
  have by_item (xs : List FeedItem) :
      xs.map (facts w.config) = (xs.map (·.item)).map fun i => facts w.config ⟨0, i⟩ := by
    rw [List.map_map]; rfl
  have l := rule kept
  rw [← e1, ← List.take_append_drop feedSize shown, List.map_append] at l
  rw [by_item, e, List.map_take, reposition_items, ← List.map_take, ← by_item]
  exact l.append_left

/-- **Ads, end to end.** With a blender that checks neighbours, no two ads touch in
the response, and `NeighbourChecker` accepts every post beside an ad. The served
filter, the cut at 48 and the server's frames keep this. The published default is
such a blender. `safe_gap` and `least_movement` are not covered. -/
theorem response_ads_fit {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      ((w.base.settings q0.switchInputs).adsOnly = false →
        (∀ ps, (w.blender (outerQuery w.config a q0) ps).checks = true) →
        ∀ l r x y, feed.items = l ++ x :: y :: r →
          (∀ i j, x.item = .ad i → y.item ≠ .ad j) ∧
          ∀ i p, (x.item = .ad i ∧ y.item = .post p) ∨ (x.item = .post p ∧ y.item = .ad i) →
            fits w (w.base.ad i) (postFacts p) = true) := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, fun _ _ l r x y e => by simp at e⟩
  · refine ⟨q0, ha, fun off checks l r x y e => ?_⟩
    have key := response_linked (ok := beside w) (fun x => by cases x <;> exact ⟨rfl, rfl⟩) hc
      (fun kept => served_filter_linked rfl (by
        have v := blend_view w (outerQuery w.config a q0) kept
        obtain ⟨sel, e, c, -⟩ := chosen_total w (outerQuery w.config a q0) (kept.map (·.item))
        obtain ⟨sel', _, e', -, -, -, -, -, clean, -⟩ := Delivery.forYouSelect_spec
          (selectorQuery w (outerQuery w.config a q0) (views w (kept.map (·.item))))
          (views w (kept.map (·.item))) off
        obtain rfl := Option.some.inj (e.symm.trans e')
        have := clean_linked w ((blend w (outerQuery w.config a q0) kept).map (·.item))
          (chosen w (outerQuery w.config a q0) (kept.map (·.item))) (by rw [List.map_map]; exact v)
          (by rw [c]; exact clean (checks _))
        rw [List.map_map] at this
        exact this)) client t c
    rw [e, List.map_append, List.map_cons, List.map_cons] at key
    have key := key.pair
    obtain ⟨_, x⟩ := x
    obtain ⟨_, y⟩ := y
    refine ⟨fun i j hi hj => ?_, fun i p hp => ?_⟩
    · obtain rfl : x = _ := hi
      obtain rfl : y = _ := hj
      cases key
    · rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> obtain rfl : x = _ := hx <;> obtain rfl : y = _ := hy <;>
        exact key

/-- With the served-post filter on, no ad in the response touches a post from the
served list. This holds for every blender. -/
theorem response_avoids_served {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      let q := feedQuery w.config (outerQuery w.config a q0)
      (XFilters.adAdjacentServedFilter.enable q = true →
        ∀ l r x y, feed.items = l ++ x :: y :: r → ∀ i p,
          (x.item = .ad i ∧ y.item = .post p) ∨ (x.item = .post p ∧ y.item = .ad i) →
            u64 p.tweetId ∉ q.servedIds) := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, fun _ l r x y e => by simp at e⟩
  · refine ⟨q0, ha, fun on l r x y e i p hp m => ?_⟩
    let q := feedQuery w.config (outerQuery w.config a q0)
    have key := response_linked (ok := fun a b => !(a.isAd && XFilters.servedPost q b) &&
        !(b.isAd && XFilters.servedPost q a)) (fun x => by cases x <;> simp [XFilters.Item.isAd, XFilters.servedPost]) hc
      (fun kept => .of_pairs fun l r a b e => by
        rw [XFilters.forYouPost, XFilters.survivors_cons, XFilters.survivors_nil, ite_eq_left on] at e
        have := (XFilters.ad_adjacent_contract q _).1 l r a b e
        cases h1 : a.isAd <;> cases h2 : b.isAd <;> simp_all) client t c
    rw [e, List.map_append, List.map_cons, List.map_cons] at key
    have key := key.pair
    have hit : XFilters.servedPost q (.post (postFacts p)) = true := List.contains_iff_mem.2 m
    obtain ⟨_, x⟩ := x
    obtain ⟨_, y⟩ := y
    have fp (n : Int) : facts w.config ⟨n, .post p⟩ = .post (postFacts p) := rfl
    have fa (n : Int) : facts w.config ⟨n, .ad i⟩ = .ad (w.base.ad i) := rfl
    rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> obtain rfl : x = _ := hx <;> obtain rfl : y = _ := hy <;>
      simp [fp, fa, hit, XFilters.Item.isAd] at key

/-- With the published default of the same-author filter, no response has an ad
and an organic post by one account. Reposted and replied-to accounts count too.
Carousel videos are not looked at. -/
theorem response_author_ads {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      ((w.base.settings q0.switchInputs).filters.enableOrganicSameAuthorAdFilter = true →
        ∀ x ∈ feed.items, ∀ y ∈ feed.items, ∀ i p, x.item = .ad i → y.item = .post p →
          0 ≤ (w.base.ad i).author → (w.base.ad i).author.toUInt64 = 0 ∨
            (w.base.ad i).author.toUInt64 ∉
              u64 p.authorId :: u64 p.retweetedUserId :: p.ancestorUsers.map u64) := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, by simp⟩
  · refine ⟨q0, ha, fun on x hx y hy i p hi hp pos => ?_⟩
    obtain ⟨_, x⟩ := x
    obtain ⟨_, y⟩ := y
    obtain rfl : x = _ := hi
    obtain rfl : y = _ := hp
    rcases item_history hc hx with k | ⟨u, hu, e1, m1⟩
    · cases k
    rcases item_history hc hy with k | ⟨v, hv, e2, m2⟩
    · cases k
    rw [← facts_bare w.config e1] at m1
    rw [← facts_bare w.config e2] at m2
    have fresh := ((XFilters.same_author_ads _ _ _).1 ((pre_mem m1).2.1 on)).2 _ rfl pos
    by_cases z : (w.base.ad i).author.toUInt64 = 0
    · exact .inl z
    · refine .inr fun k => fresh ?_
      refine List.mem_flatMap.2 ⟨postFacts p, List.mem_filterMap.2 ⟨_, (pre_mem m2).1, rfl⟩,
        List.mem_filter.2 ⟨k, decide_eq_true ?_⟩⟩
      exact UInt64.pos_iff_ne_zero.2 z

/-- **Pushed posts.** A pushed post in the response is the one that the request
named. No organic post is that post or a repost of it. The video carousel is not
part of this. -/
theorem response_push {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      (∀ x ∈ feed.items, ∀ v, x.item = .pushToHome v → q0.pushToHomePostId = some v.tweetId ∧
        ∃ p, a.pushed = .ok (some p) ∧ v = { p with tweetId := v.tweetId }) ∧
      ∀ x ∈ feed.items, ∀ b, x.item = .post b → ∀ p, q0.pushToHomePostId = some p →
        u64 b.tweetId ≠ u64 p ∧ u64 b.retweetedTweetId ≠ u64 p := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, by simp⟩
  · refine ⟨q0, ha, fun x hx v hv => ?_, fun x hx b hb p hp => ?_⟩
    · obtain ⟨_, x⟩ := x
      obtain rfl : x = _ := hv
      rcases item_history hc hx with k | ⟨u, hu, e, -⟩
      · cases k
      obtain ⟨_, u⟩ := u
      obtain rfl : u = .pushToHome v := by cases u <;> first | exact e.symm | cases e
      rcases feed_source hu with ⟨-, k⟩ | ⟨v', p, h1, h2, k⟩ | ⟨e, k⟩
      · unfold RequestFlow.scoredItems Entry.sourceItems at k
        rcases List.mem_append.1 k with k | k
        · obtain ⟨_, -, k⟩ := List.mem_map.1 k; cases k
        · split at k
          · cases List.mem_singleton.1 k
          · cases k
      · cases k
        exact ⟨h2, p, h1, rfl⟩
      · cases e <;> cases k
    · obtain ⟨_, x⟩ := x
      obtain rfl : x = _ := hb
      rcases item_history hc hx with k | ⟨u, hu, e, m⟩
      · cases k
      rw [← facts_bare w.config e] at m
      have pushed : (feedQuery w.config (outerQuery w.config a q0)).pushToHome = some (u64 p) :=
        congrArg (Option.map u64) hp
      have := (pre_mem m).2.2 (by rw [pushed]; rfl)
      have fp (n : Int) : facts w.config ⟨n, .post b⟩ = .post (postFacts b) := rfl
      simp only [fp, XFilters.notPushed, pushed, Option.getD_some, Bool.and_eq_true, bne_iff_ne] at this
      exact this

/-! ### Ads-only timelines -/

theorem no_post_no_served (q : FQuery) : ∀ (xs up : List XFilters.Item),
    (∀ x ∈ up ++ xs, x.post? = none) → XFilters.findServed q up xs = none
  | [], _, _ => by unfold XFilters.findServed; rfl
  | x :: xs, up, h => by
    have ih := no_post_no_served q xs (x :: up) (by
      intro y hy; refine h y ?_
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | hy | hy <;> simp_all)
    have free (ys : List XFilters.Item) (hs : ∀ y ∈ ys, y.post? = none) :
        ys.head?.any (XFilters.servedPost q) = false := by
      cases ys with
      | nil => rfl
      | cons y ys =>
        have := hs y List.mem_cons_self
        cases y <;> first | rfl | cases this
    have h1 := free up fun y hy => h y (List.mem_append_left _ hy)
    have h2 := free xs fun y hy => h y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    unfold XFilters.findServed
    cases x <;> simp only [h1, h2, ih, Bool.false_eq_true, ite_false]

theorem no_post_post_filters (q : FQuery) (xs : List XFilters.Item) (h : ∀ x ∈ xs, x.post? = none) :
    XFilters.survivors XFilters.forYouPost q xs = xs := by
  rw [XFilters.forYouPost, XFilters.survivors_cons, XFilters.survivors_nil]
  split
  · show (XFilters.adAdjacent q xs).1 = xs
    have done : ∀ n, XFilters.settle q n xs = (xs, []) := by
      intro n
      cases n with
      | zero => rfl
      | succ n => simp only [XFilters.settle, XFilters.settleStep, no_post_no_served q xs [] h, Option.map_none]
    unfold XFilters.adAdjacent
    split
    · rfl
    · simp only [done, List.isEmpty_nil, ite_true]
  · rfl

theorem no_post_pre_filters (q : FQuery) (xs : List XFilters.Item) (h : ∀ x ∈ xs, x.post? = none) :
    XFilters.survivors XFilters.forYouPre q xs = xs := by
  have authors : XFilters.organicAuthors xs = [] := by
    unfold XFilters.organicAuthors
    rw [List.filterMap_eq_nil_iff.2 h]; rfl
  have one : (XFilters.organicSameAuthorAdFilter.run q xs).1 = xs := by
    refine List.filter_eq_self.2 fun x _ => ?_
    rw [authors]; cases x <;> simp [XFilters.adAuthorFresh]
  have two : (XFilters.pushToHomeDedupFilter.run q xs).1 = xs := by
    refine List.filter_eq_self.2 fun x hx => ?_
    have := h x hx
    cases x <;> first | rfl | cases this
  simp only [XFilters.forYouPre, XFilters.survivors_cons, XFilters.survivors_nil, one, ite_self, two]

def isAd : Entry.Item → Bool | .ad _ => true | _ => false

/-- **Ads-only.** Such a response is made of fetched ads and server frames. It has
no organic post, push, prompt, row or survey, even if those were fetched. It shows
every fetched ad, up to 48. -/
theorem response_ads_only {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      ((w.base.settings q0.switchInputs).adsOnly = true → feed = ⟨[], none⟩ ∨
        let fetched := (feedItems w.config (stages w s) a (outerQuery w.config a q0)).map (·.item)
        (∀ i ∈ own feed, isAd i = true ∧ i ∈ fetched) ∧
        (own feed).length = min 48 (fetched.countP isAd)) := by
  obtain ⟨q0, ha, rfl | ⟨out, t, c, hc, rfl⟩⟩ := response_parts h
  · exact ⟨q0, ha, fun _ => .inl rfl⟩
  · refine ⟨q0, ha, fun on => .inr ?_⟩
    have hown := own_eq hc client t c
    obtain ⟨-, -, kept, shown, h1, h2, e⟩ := id hc
    generalize hq : outerQuery w.config a q0 = q at *
    have on' : (w.base.settings q.switchInputs).adsOnly = true := by rw [← hq]; exact on
    let its := feedItems w.config (stages w s) a q
    have none1 : ∀ x ∈ its, (facts w.config x).post? = none := by
      intro x hx
      rcases feed_source hx with ⟨k, -⟩ | ⟨_, _, -, -, rfl⟩ | ⟨e, k⟩
      · exact absurd (show (w.base.settings q.switchInputs).adsOnly = false from k) (by simp [on'])
      · rfl
      · obtain ⟨_, x⟩ := x
        obtain rfl : x = _ := k
        cases e <;> rfl
    have pre : kept.map (facts w.config) = its.map (facts w.config) := by
      rw [h1.1]
      exact no_post_pre_filters _ _ (by simpa using none1)
    have count (xs : List FeedItem) : (xs.map (·.item)).countP isAd =
        (xs.map (facts w.config)).countP XFilters.Item.isAd := by
      rw [List.countP_map, List.countP_map]
      exact List.countP_congr fun ⟨_, i⟩ _ => by cases i <;> exact Iff.rfl
    have ads := blend_ads_only (w := w) (q := q) on' kept
    have allAds : ∀ x ∈ blend w q kept, isAd x.item = true := by
      intro x hx
      have : view w x.item ∈ (blend w q kept).map fun x => view w x.item := List.mem_map.2 ⟨x, hx, rfl⟩
      rw [ads] at this
      obtain ⟨d, hd, k⟩ := List.mem_map.1 this
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd
      obtain ⟨_, i⟩ := x
      cases i <;> first | rfl | cases k
    have size : (blend w q kept).length = (kept.map (·.item)).countP isAd := by
      have := congrArg List.length ads
      rw [List.length_map, List.length_map, List.length_map] at this
      rw [this, views]
      induction kept.map (·.item) with
      | nil => rfl
      | cons i is ih => cases i <;>
        simpa [List.filterMap_cons, view, Delivery.adsOf, Delivery.Item.ad?, isAd, List.countP_cons] using ih
    have post : shown.length = (blend w q kept).length := by
      have := congrArg List.length h2.1
      rw [no_post_post_filters, List.length_map, List.length_map] at this
      · exact this
      · intro y hy
        obtain ⟨⟨_, i⟩, hx, rfl⟩ := List.mem_map.1 hy
        have := allAds _ hx
        cases i <;> first | rfl | cases this
    rw [hown]
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have m : x.item ∈ out.selected.map (·.item) := List.mem_map.2 ⟨x, hx, rfl⟩
      rw [e, List.map_take, reposition_items] at m
      obtain ⟨z, hz, k⟩ := List.mem_map.1 (List.mem_of_mem_take m)
      have hz := (runs_mem h2 hz).1
      have ad := allAds z hz
      rw [k] at ad
      have back : (bare x).item = x.item := by
        obtain ⟨_, i⟩ := x; cases i <;> first | rfl | cases ad
      rw [back]
      refine ⟨ad, ?_⟩
      have m := (blend_bag w q kept).mem (List.mem_map.2 ⟨z, hz, rfl⟩)
      obtain ⟨u, hu, k'⟩ := List.mem_map.1 m
      exact List.mem_map.2 ⟨u, (runs_mem h1 hu).1, k'.trans k⟩
    · have l : out.selected.length = (out.selected.map (·.item)).length := by simp
      rw [List.length_map, List.length_map, l, e, List.map_take, reposition_items, List.length_take,
        List.length_map, post, size, count, pre, ← count]
      rfl

/-! ## 10. `RequestFlow.lean` with nothing assumed about the blender -/

theorem same_posts {f g : Entry.Feed} (h : SameFeed f g) {P : Entry.Post → Prop}
    (k : ∀ y ∈ g.items, ∀ p ∈ posts y.item, P p) : ∀ y ∈ f.items, ∀ p ∈ posts y.item, P p := by
  intro y hy p hp
  have : y.item ∈ f.items.map (·.item) := List.mem_map.2 ⟨y, hy, rfl⟩
  rw [h.1] at this
  obtain ⟨z, hz, e⟩ := List.mem_map.1 this
  exact k z hz p (e ▸ hp)

/-- Every post and carousel video in a response passed every filter. -/
theorem response_posts {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      ∀ y ∈ feed.items, ∀ p ∈ posts y.item,
        RequestFlow.From w.config a (outerQuery w.config a q0) { p with supplementaryFrame := none } := by
  obtain ⟨g, hg, same⟩ := serves_connected h
  obtain ⟨q0, ha, k⟩ := RequestFlow.response_posts hg
  exact ⟨q0, ha, same_posts same k⟩

/-- Muted words, own posts, seen posts, and blocked and muted authors stay out. -/
theorem response_exclusions {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} (hq : r.query = some p)
    (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    (∀ ms d, calls.viewer = .returns ms (some d) → ms < Entry.viewerTimeoutMs → d.mutedKeywords ≠ [] →
      (∀ t, w.base.ext.mutes d.mutedKeywords t = true → w.base.ext.mayMatch d.mutedKeywords t = true) →
      ∀ y ∈ feed.items, ∀ b ∈ posts y.item, w.base.ext.mutes d.mutedKeywords b.tweetText = false) ∧
    ∀ y ∈ feed.items, ∀ b ∈ posts y.item, b.authorId ≠ p.viewerId ∧ b.tweetId ∉ p.seenIds ∧
      (b.retweetedTweetId ≠ 0 → b.retweetedTweetId ∉ p.seenIds) ∧
      ∀ i ∈ a.blocked.getD [] ++ a.muted.getD [], (u64 b.authorId).toInt64 ≠ i := by
  obtain ⟨g, hg, same⟩ := serves_connected h
  refine ⟨fun ms d hv fast words sound => same_posts same
    (RequestFlow.muted_words_stay_out (cfg := w.config) hq hv fast words sound hg), ?_⟩
  obtain ⟨q0, ha, k⟩ := RequestFlow.never_returned hq hg
  exact same_posts same fun y hy b hb =>
    let ⟨k1, k2, k3, k4, _⟩ := k y hy b hb
    ⟨k1, k2, k3, k4⟩

/-- An in-network-only request, or a stored opt-out that arrives in time, gives
only posts by followed accounts and posts stored in the cache. Pushed posts are
outside this, as `RequestFlow.pushed_post_ignores_opt_out` shows. -/
theorem response_in_network {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} (thunder : RequestFlow.FollowsOnly a)
    (hq : r.query = some p)
    (off : p.inNetworkOnly = true ∨ ∃ ms d, calls.viewer = .returns ms (some d) ∧
      ms < Entry.viewerTimeoutMs ∧ d.allowForYouRecommendations = some false)
    (h : Entry.Serves env client (Composed w s a) e r calls (.ok feed)) :
    ∃ q, Entry.Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ∀ y ∈ feed.items, ∀ b ∈ posts y.item,
        (b.inNetwork = true ∧ u64 b.authorId ∈ RequestFlow.followedIds a) ∨
          RequestFlow.Stored w.config a q b := by
  obtain ⟨g, hg, same⟩ := serves_connected h
  rcases off with flag | ⟨ms, d, hv, fast, off⟩
  · obtain ⟨q, ha, k⟩ := RequestFlow.request_flag_reaches_feed thunder hq flag hg
    exact ⟨q, ha, same_posts same k⟩
  · obtain ⟨q, ha, k⟩ := RequestFlow.opt_out_reaches_feed thunder hq hv fast off hg
    exact ⟨q, ha, same_posts same k⟩

/-- The rendered timeline: at most 35 focal posts, all distinct, all passed. -/
theorem timeline_posts {w : Wiring} {s : FilterComposition.Services} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {nowId : Int} {serializes : Entry.Timeline → Bool} {e : Entry.Endpoint}
    {r : Entry.Request} {calls : Entry.Calls} {t : Entry.Timeline}
    (h : Entry.ServesUrt env client nowId serializes (Composed w s a) e r calls (.ok t)) :
    ∃ q0, Entry.Admits env e r calls.viewer calls.resurrection (.ok q0) ∧
      (t.entries.filterMap Entry.Entry.focal).length ≤ 35 ∧
      (t.entries.filterMap Entry.Entry.focal).Nodup ∧
      ∀ i ∈ t.entries.filterMap Entry.Entry.focal, ∃ p,
        RequestFlow.From w.config a (outerQuery w.config a q0) p ∧ i = Entry.i64 p.tweetId :=
  RequestFlow.timeline_posts_passed (timeline_connected h)

/-- Every valid request gets a response, unless a trace frame is due and Jetfuel
never answers. So the theorems above are about something. -/
theorem request_gets_feed {env : Entry.Env} {client : Entry.Client} {e : Entry.Endpoint}
    {r : Entry.Request} {p : Entry.ProtoQuery} (w : Wiring) (s : FilterComposition.Services) (a : Answers)
    (calls : Entry.Calls) (hq : r.query = some p) (hv : p.viewerId ≠ 0)
    (trace : a.trace = none ∨ ∃ o, Entry.Awaited calls.traceFrame o) :
    ∃ feed, Entry.Serves env client (Composed w s a) e r calls (.ok feed) :=
  Entry.response_exists calls hq hv fun q => by
    have h := compose_composed w s a q
    refine ⟨_, h, fun k => ?_⟩
    rcases trace with n | t
    · rw [Entry.requestsTraceFrame, h.2.1, n] at k
      exact absurd k (by simp)
    · exact t

/-! ## 11. Worked responses

Each goes from a request to a response through the filters, the published default
blender, the module insertion, the served filter and the server's cards. The IDs,
texts and service answers are made up. -/

/-- `Delivery.planFrames` with sorts that the kernel can run. -/
theorem planFrames_eq (fs : List Delivery.Frame) (len : Nat) : Delivery.planFrames fs len =
    (((((fs.eraseDups.filterMap fun f => match Delivery.placement f.1 with
        | some (.pinned r) => some (r, f) | _ => none).foldr
          (Delivery.insertBy fun a b => decide (a.1 ≤ b.1)) []).map fun (x : Nat × Delivery.Frame) => (0, x.2)) ++
      Delivery.slottedRoutes.flatMap fun route => match Delivery.placement route with
        | some p => (p.slots len).zip ((fs.eraseDups.filter (·.1 == route)).foldr
            (Delivery.insertBy fun a b => decide (a.2 ≤ b.2)) [])
        | none => []).foldr (Delivery.insertBy fun a b =>
          decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.2 ≤ b.2.2))) []).take Delivery.maxFrames := by
  unfold Delivery.planFrames
  dsimp only
  rw [Delivery.mergeSort_eq_insert (fun a b : Nat × Delivery.Frame =>
      decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.2 ≤ b.2.2)))
      (fun a b c h k => by simp at *; omega) (fun a b => by simp; omega),
    Delivery.mergeSort_eq_insert (fun a b : Nat × Delivery.Frame => decide (a.1 ≤ b.1))
      (fun a b c h k => by simp at *; omega) (fun a b => by simp; omega)]
  congr 4
  funext route
  cases Delivery.placement route with
  | none => rfl
  | some p =>
    dsimp only
    rw [Delivery.mergeSort_eq_insert (fun a b : Delivery.Frame => decide (a.2 ≤ b.2))
      (fun a b c h k => by simp at *; omega) (fun a b => by simp; omega)]

/-- The card under the first post is on. `attach` sets `supplementaryFrame`. -/
def env (attach : Bool) : Entry.Env :=
  { RequestFlow.env with evalSwitches := fun _ =>
      { underTheHood := true, underTheHoodFrame := true, postHeadsCard := true
        supplementaryFrame := attach } }

/-- Three ads. One is by the author of post 11. -/
def wiring (filters : XFilters.Params) (adsOnly : Bool) : Wiring where
  base := { RequestFlow.cfg with
    settings := fun _ => { filters, adsOnly, servedHistory := false }
    ad := fun
      | "tea" => { postId := 90, author := 50, risk := .low }
      | "own" => { postId := 91, author := 21 }
      | _ => { postId := 92, author := 52 } }
  impression := fun | "tea" => 1 | "own" => 2 | _ => 3
  insertPosition := fun | "tea" => 1 | "own" => 4 | _ => 8

/-- Phoenix returns posts 11 to 16 and `others`. Post 11 is medium risk, so no low
risk ad may sit beside it. Post 13 has a heads card. -/
def world (others : List XFilters.Cand) (row : Bool) : Answers where
  source := fun
    | .phoenix, _ => .ok ((List.range 6).map (fun n =>
        { id := u64 (11 + n), author := u64 (21 + n), text := "hello" }) ++ others)
    | _, _ => .ok []
  dress := fun _ c => {
    tweetId := 0, brandSafetyVerdict := some (if c.id = 11 then 3 else 1)
    topHeads := if c.id = 13 then [⟨"like", 1, 1⟩] else [] }
  pushed := .ok (some { tweetId := 0 })
  carouselTapped := true
  extra := fun
    | .ads => .ok [(0, .ad "tea"), (0, .ad "own"), (0, .ad "coffee")]
    | .whoToFollow => .ok (if row then [(0, .whoToFollow true)] else [])
    | .prompts => .ok [(0, .prompt .cover)]
    | .jetfuelFrame => .ok [(0, .frame {
        payload := "game", route := "/cards/nfl/timeline/pinned"
        fetchRoute := "/cards/nfl/timeline/pinned" })]
    | .feedSurvey => .ok [(0, .survey)]
    | _ => .ok []

/-- Post 700 as an ordinary candidate. -/
def ordinary : List XFilters.Cand := [{ id := 700, author := 30, text := "hello" }]

/-- Three short videos. The last is post 700. -/
def clips : List XFilters.Cand := [(41, 51), (42, 52), (700, 53)].map fun x =>
  { id := x.1, author := x.2, text := "clip", hasVideo := some true, aspect := some (.fin 0)
    openScore := some (.fin 1), brand := some .safe }

/-- A request opened from a notification about post 700. -/
def ask : Entry.ProtoQuery := { viewerId := 9, pushToHomePostId := 700 }

def calls : Entry.Calls where
  viewer := .returns 10 (some {})
  resurrection := .returns 0 (some none)
  traceFrame := .hangs
  card := fun _ => .returns 5 (some "card")

def queryOf (attach : Bool) (p : Entry.ProtoQuery) : Entry.Query :=
  Entry.adjust (env attach) .forYou { query := some p } p
    (Entry.buildQuery (env attach) .forYou [] p (.ok {}) (.ok none))

/-- What an item is. `card` tells whether a post carries a supplementary frame. -/
inductive Row where
  | post (id : Nat) (card : Bool)
  | push (id : Nat)
  | ad (entryId : String)
  | prompt | follow | survey | unset
  | frame (route : String)
  | videos (ids : List Nat)
  deriving DecidableEq

def row (x : FeedItem) : Int × Row :=
  (x.position, match x.item with
    | .post p => .post p.tweetId p.supplementaryFrame.isSome
    | .pushToHome p => .push p.tweetId
    | .ad s => .ad s
    | .prompt _ => .prompt
    | .whoToFollow _ => .follow
    | .survey => .survey
    | .frame f => .frame f.route
    | .carousel vs => .videos (vs.map (·.tweetId))
    | .unset => .unset)

/-- The request `p` gets a response with these items, each after its `position`. -/
def Shows (attach : Bool) (w : Wiring) (a : Answers) (p : Entry.ProtoQuery) (rows : List (Int × Row)) :
    Prop :=
  ∃ feed, Entry.Serves (env attach) RequestFlow.client (Composed w FilterComposition.silent a) .forYou
    { query := some p } calls (.ok feed) ∧ feed.items.map row = rows

def output (attach : Bool) (w : Wiring) (a : Answers) (p : Entry.ProtoQuery) : Entry.PipelineOutput :=
  compose w FilterComposition.silent a (queryOf attach p)

theorem shows_of {attach : Bool} {w : Wiring} {a : Answers} {p : Entry.ProtoQuery}
    {rows : List (Int × Row)} (viewer : p.viewerId = 9) (trace : a.trace = none)
    (e : (Entry.finish RequestFlow.client (output attach w a p) .failed fun i =>
      Entry.settled Entry.cardBudgetMs (calls.card i)).items.map row = rows) :
    Shows attach w a p rows := by
  refine ⟨_, ⟨.ok (queryOf attach p), ⟨.ok {}, .ok none, .inl rfl, .inl rfl, ?_⟩, _, ?_, rfl⟩, e⟩
  · exact ((Entry.admit_ok rfl).2 ⟨by rw [viewer]; decide, rfl⟩).symm
  · rw [Entry.FeedFor, ite_eq_right (show (queryOf attach p).userId ∉ Entry.testUsers from
      (show p.viewerId ∉ Entry.testUsers by rw [viewer]; decide))]
    refine ⟨output attach w a p, compose_composed .., _, _, fun k => ?_, fun i => Entry.settled_settles _ _, rfl⟩
    rw [Entry.requestsTraceFrame, show (output attach w a p).trace = none from trace] at k
    exact absurd k (by simp)

/-- Runs a worked response. `mergeSort` does not reduce in the kernel, so the
sorts are replaced by equal insertion sorts first. -/
macro "run_feed" : tactic => `(tactic| (
  simp only [output, compose, select, blend, chosen, Delivery.forYouSelect, selectorQuery, wiring,
    Delivery.Blender.run, Delivery.slotSpread, Delivery.requested_eq, Delivery.addModules,
    Delivery.insertFrames, planFrames_eq]
  decide +kernel))

/-- **One full response.** The pinned card and the pushed post come first. The
blender lifts post 13 to the top, because the first ad may not touch post 11. The
ad by a shown author is dropped, and so is the organic copy of post 700. The server
adds the card under post 13. -/
theorem full_response : Shows false (wiring {} false) (world ordinary true) ask
    [(0, .frame "/cards/nfl/timeline/pinned"), (0, .push 700), (0, .prompt), (0, .post 13 false),
      (0, .frame Entry.headsRoute), (1, .ad "tea"), (2, .post 12 false), (3, .post 11 false),
      (6, .follow), (4, .post 14 false), (5, .post 15 false), (6, .post 16 false), (12, .survey)] :=
  shows_of rfl rfl (by run_feed)

/-- With `supplementaryFrame` the card is part of post 13 and takes no row. -/
theorem attached_card : Shows true (wiring {} false) (world ordinary true) ask
    [(0, .frame "/cards/nfl/timeline/pinned"), (0, .push 700), (0, .prompt), (0, .post 13 true),
      (1, .ad "tea"), (2, .post 12 false), (3, .post 11 false), (6, .follow), (4, .post 14 false),
      (5, .post 15 false), (6, .post 16 false), (12, .survey)] :=
  shows_of rfl rfl (by run_feed)

/-- The same world in ads-only mode. The pushed post that the viewer asked for is
gone too. The ad by post 11's author stays, since no post is there to clash with. -/
theorem ads_only_response : Shows false (wiring {} true) (world ordinary true) ask
    [(0, .ad "tea"), (1, .ad "own"), (2, .ad "coffee")] :=
  shows_of rfl rfl (by run_feed)

def carouselOn : XFilters.Params :=
  { enableVideoCarousel := true, enableVideoCarouselTakeFromFeed := true }

/-- **A pushed post can be shown twice.** `PushToHomeDedupFilter` looks at organic
posts only. Post 700 is pinned at the top and is also a video in the carousel. -/
theorem push_repeats_in_carousel :
    Shows false (wiring carouselOn false) (world clips false) ask
      [(0, .frame "/cards/nfl/timeline/pinned"), (0, .push 700), (0, .prompt), (0, .post 13 false),
        (0, .frame Entry.headsRoute), (1, .ad "tea"), (2, .post 12 false), (3, .post 11 false),
        (6, .videos [41, 42, 700]), (4, .post 14 false), (5, .post 15 false), (6, .post 16 false),
        (12, .survey)] :=
  shows_of rfl rfl (by run_feed)

/-- The served-post filter on, with post 13 served before and allowed back. -/
def refilling : XFilters.Params :=
  { enableAdAdjacentServedFilter := true, enableServedFilterAllRequests := false }

def again : Entry.ProtoQuery := { ask with servedIds := [13] }

/-- The filter moves post 14 between post 13 and the ad. Positions then count rows,
where they counted blended items before. -/
theorem served_filter_response : Shows false (wiring refilling false) (world ordinary true) again
    [(0, .frame "/cards/nfl/timeline/pinned"), (1, .push 700), (2, .prompt), (3, .post 13 false),
      (3, .frame Entry.headsRoute), (4, .post 14 false), (5, .ad "tea"), (6, .post 12 false),
      (7, .post 11 false), (8, .follow), (9, .post 15 false), (10, .post 16 false), (11, .survey)] :=
  shows_of rfl rfl (by run_feed)

theorem push_position (c : Nat) (xs : List Entry.Item) : ∀ o a, ∀ x ∈ place c o a xs,
    isPush x.item = true → x.position = 0 := by
  induction xs with
  | nil => intro o a x h; cases h
  | cons y ys ih =>
    intro o a x h p
    cases y <;> simp only [place, List.mem_cons] at h <;> rcases h with rfl | h <;>
      first | exact ih _ _ x h p | rfl | cases p

/-- **`RequestFlow.Connected` leaves this output out.** It requires each item to
keep the position that the blender wrote, but the served filter writes new ones.
`composed_connected` states what remains true: only positions differ. -/
theorem positions_do_not_connect :
    let w := wiring refilling false
    let out := output false w (world ordinary true) again
    Composed w FilterComposition.silent (world ordinary true) (queryOf false again) out ∧
      ¬ RequestFlow.Connected w.config (stages w FilterComposition.silent) (world ordinary true)
        (queryOf false again) out := by
  refine ⟨compose_composed .., fun ⟨_, _, kept, shown, _, ⟨_, rest, p⟩, e⟩ => ?_⟩
  have push : (output false (wiring refilling false) (world ordinary true) again).selected.any
      (fun x => isPush x.item && x.position == 1) = true := by run_feed
  obtain ⟨x, hx, k⟩ := List.any_eq_true.1 push
  rw [e] at hx
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  have m := p.mem_iff.1 (List.mem_append_left rest (List.mem_of_mem_take hx))
  have := push_position _ _ _ _ x m k.1
  omega

end ForYou.FeedComposition
