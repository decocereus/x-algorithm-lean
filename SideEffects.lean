import RequestFlow
import Thunder

/-!
# What one request leaves for the next

Home Mixer returns its response and then writes to Redis, Manhattan and Kafka. This file
models those writes, what a later request reads back, and why the returned response stays
as it was. The definitions are written by hand from xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122. `checks/SideEffects.py` compares them with the
Rust. `notes/SideEffects.md` lists the results, the outside dependencies and the gaps.
-/

namespace ForYou.SideEffects
open XFilters (F64 Cand survivors phoenixPre phoenixPost settled strip)
open RequestFlow (u64 Config Answers Stages innerQuery outerQuery innerPosts hydrated retrieved
  cachedPosts From follows feedItems facts feedQuery feedSize followedIds hasCached Connected posts
  cfg ask profile client env calls answers queryOf world wire)

/-! ## 1. What the cache writer stores -/

section Writer
variable {α : Type}

/-- `weighted_score.is_some_and(|s| s > 0.0)`. -/
def positive (w : Option F64) : Bool := w.any (F64.lt (.fin 0) ·)

/-- What redis_post_candidate_cache_side_effect.rs reads from a candidate and from
the switches. `rank` is the sort by `CarouselScoring::rank`. -/
structure Writer (α : Type) where
  weight : α → Option F64
  only : α → Bool := fun _ => false
  rank : List α → List α := id
  rank_perm : ∀ xs, (rank xs).Perm xs := by exact fun xs => .refl xs
  cap : Nat := 750
  extras : Nat := 30

def lighter (W : Writer α) (a b : α) : Bool :=
  ((W.weight a).getD .ninf).lt ((W.weight b).getD .ninf)

def place (W : Writer α) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lighter W x y then y :: place W x ys else x :: y :: ys

/-- `sort_by` on the weighted score, descending. Ties keep their order. -/
def heaviest (W : Writer α) (xs : List α) : List α := xs.foldr (place W) []

/-- `get_candidates_to_cache` on `selected` followed by `non_selected`. -/
def toCache (W : Writer α) (xs : List α) : List α :=
  let ok := xs.filter fun x => positive (W.weight x)
  (heaviest W (ok.filter (!W.only ·))).take W.cap ++ (W.rank (ok.filter W.only)).take W.extras

theorem place_perm (W : Writer α) (x : α) (ys : List α) : (place W x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold place
    split
    · exact (ih.cons y).trans (.swap ..)
    · exact .refl _

theorem heaviest_perm (W : Writer α) (xs : List α) : (heaviest W xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (place_perm W x _).trans (ih.cons x)

/-- The writer drops posts. It invents and repeats none. -/
theorem toCache_perm (W : Writer α) (xs : List α) : ∃ rest, (toCache W xs ++ rest).Perm xs := by
  let ok := xs.filter fun x => positive (W.weight x)
  let a := heaviest W (ok.filter (!W.only ·))
  let b := W.rank (ok.filter W.only)
  refine ⟨a.drop W.cap ++ (b.drop W.extras ++ xs.filter fun x => !positive (W.weight x)), ?_⟩
  have h1 : (a ++ b).Perm ok := by
    refine ((heaviest_perm W _).append (W.rank_perm _)).trans ?_
    exact List.perm_append_comm.trans (List.filter_append_perm W.only ok)
  have h2 : ((a.take W.cap ++ b.take W.extras) ++ (a.drop W.cap ++ b.drop W.extras)).Perm ok := by
    refine List.Perm.trans ?_ h1
    conv => rhs; rw [← List.take_append_drop W.cap a, ← List.take_append_drop W.extras b]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have h3 := (h2.append_right (xs.filter fun x => !positive (W.weight x))).trans
    (List.filter_append_perm (fun x => positive (W.weight x)) xs)
  simpa only [toCache, List.append_assoc] using h3

theorem toCache_mem {W : Writer α} {xs : List α} {x : α} (h : x ∈ toCache W xs) :
    x ∈ xs ∧ positive (W.weight x) = true := by
  have key : x ∈ xs.filter fun x => positive (W.weight x) := by
    rcases List.mem_append.1 h with h | h
    · exact (List.mem_filter.1 ((heaviest_perm W _).mem_iff.1 (List.mem_of_mem_take h))).1
    · exact (List.mem_filter.1 ((W.rank_perm _).mem_iff.1 (List.mem_of_mem_take h))).1
  exact List.mem_filter.1 key

/-- How many stored posts the reader counts. -/
theorem toCache_count (W : Writer α) (xs : List α) :
    (toCache W xs).countP (!W.only ·) =
      min W.cap (xs.countP fun x => positive (W.weight x) && !W.only x) := by
  have h1 : ∀ x ∈ (heaviest W ((xs.filter fun x => positive (W.weight x)).filter (!W.only ·))).take W.cap,
      (!W.only x) = true := fun x hx =>
    (List.mem_filter.1 ((heaviest_perm W _).mem_iff.1 (List.mem_of_mem_take hx))).2
  have h2 : ∀ x ∈ (W.rank ((xs.filter fun x => positive (W.weight x)).filter W.only)).take W.extras,
      ¬(!W.only x) = true := fun x hx => by
    have := (List.mem_filter.1 ((W.rank_perm _).mem_iff.1 (List.mem_of_mem_take hx))).2
    simp [this]
  rw [toCache, List.countP_append, List.countP_eq_length.2 h1, List.countP_eq_zero.2 h2,
    List.length_take, (heaviest_perm W _).length_eq, List.filter_filter, ← List.countP_eq_length_filter,
    Nat.add_zero]
  congr 1
  exact List.countP_congr fun x _ => by rw [Bool.and_comm]

/-- **When the next request can use the cache.** The reader wants 500 posts, so the
writer must have been handed 500 posts for the feed with a positive weighted score. -/
theorem usable_iff (W : Writer α) (xs : List α) (cap : RequestFlow.cacheThreshold ≤ W.cap) :
    RequestFlow.cacheThreshold ≤ (toCache W xs).countP (!W.only ·) ↔
      RequestFlow.cacheThreshold ≤ xs.countP fun x => positive (W.weight x) && !W.only x := by
  rw [toCache_count]; omega

/-- A post without a positive weighted score is never stored. -/
theorem unscored_not_cached (W : Writer α) (xs : List α)
    (h : ∀ x ∈ xs, positive (W.weight x) = false) : toCache W xs = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have := toCache_mem hx
    exact Bool.false_ne_true ((h x this.1).symm.trans this.2)

end Writer

/-! ## 2. Redis over time -/

section Redis
variable {K α : Type} [DecidableEq K]

/-- `REDIS_TTL_SECONDS`, in milliseconds. -/
def ttlMs : Nat := 180000

/-- One `SET`: its key, when its request read the social lists, and the posts. -/
structure Slot (K α : Type) where
  key : K
  readAt : Nat
  posts : List α

/-- Commit time and value. The newest commit comes first. -/
abbrev Log (K α : Type) := List (Nat × Slot K α)

/-- `GET`: the last committed value, for 180 seconds from its commit. -/
def get (log : Log K α) (k : K) (now : Nat) : Option (Slot K α) :=
  (log.find? fun c => decide (c.2.key = k)).bind fun c =>
    if now < c.1 + ttlMs then some c.2 else none

/-- One cache: committed writes, and writes still in flight. -/
structure State (K α : Type) where
  now : Nat := 0
  log : Log K α := []
  pending : List (Slot K α) := []

/-- `make t k ps`: a request that reads at `t` without a usable cache stores `ps`.
A response is returned before its write ends, so other requests run in between.
A write can be lost, and it can end in any order. `miss` has no condition, since a
`GET` can time out. `hit` stores nothing, as in the writer's `enable`. -/
inductive Step (usable : List α → Bool) (make : Nat → K → List α → Prop) :
    State K α → State K α → Prop where
  | wait (s) (n : Nat) : Step usable make s { s with now := s.now + n }
  | hit (s) {k : K} {e : Slot K α} : get s.log k s.now = some e → usable e.posts = true →
      Step usable make s s
  | miss (s) {k : K} {ps : List α} : make s.now k ps →
      Step usable make s { s with pending := ⟨k, s.now, ps⟩ :: s.pending }
  | commit (s) (l r : List (Slot K α)) (e : Slot K α) : s.pending = l ++ e :: r →
      Step usable make s { s with log := (s.now, e) :: s.log, pending := l ++ r }
  | lose (s) (l r : List (Slot K α)) (e : Slot K α) : s.pending = l ++ e :: r →
      Step usable make s { s with pending := l ++ r }

inductive Reach (usable : List α → Bool) (make : Nat → K → List α → Prop) : State K α → Prop where
  | start : Reach usable make {}
  | step {s t} : Reach usable make s → Step usable make s t → Reach usable make t

variable {usable : List α → Bool} {make : Nat → K → List α → Prop}

theorem mem_rest {α : Type} {p l r : List α} {e x : α} (eq : p = l ++ e :: r) (h : x ∈ l ++ r) :
    x ∈ p := by
  rw [eq]
  exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h =>
    List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem provenance {s : State K α} (h : Reach usable make s) :
    (∀ e ∈ s.pending, make e.readAt e.key e.posts ∧ e.readAt ≤ s.now) ∧
    (∀ c ∈ s.log, make c.2.readAt c.2.key c.2.posts ∧ c.2.readAt ≤ c.1 ∧ c.1 ≤ s.now) := by
  induction h with
  | start => exact ⟨by simp, by simp⟩
  | step _ st ih =>
    obtain ⟨hp, hl⟩ := ih
    cases st with
    | wait n =>
      exact ⟨fun e he => ⟨(hp e he).1, Nat.le_add_right_of_le (hp e he).2⟩,
        fun c hc => ⟨(hl c hc).1, (hl c hc).2.1, Nat.le_add_right_of_le (hl c hc).2.2⟩⟩
    | hit => exact ⟨hp, hl⟩
    | miss m =>
      refine ⟨fun e he => ?_, hl⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨m, Nat.le_refl _⟩
      · exact hp e he
    | commit l r e eq =>
      refine ⟨fun x hx => hp x (mem_rest eq hx), fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · have := hp e (by rw [eq]; simp)
        exact ⟨this.1, this.2, Nat.le_refl _⟩
      · exact hl c hc
    | lose l r e eq => exact ⟨fun x hx => hp x (mem_rest eq hx), hl⟩

/-- **Where a cached answer comes from.** Every answer is the work of one request
that had no usable cache, ended less than 180 seconds ago. A chain of cached
responses cannot pass it on. The time between that request's reads and its write has
no bound here. -/
theorem answer_origin {s : State K α} (h : Reach usable make s) {k : K} {e : Slot K α}
    (g : get s.log k s.now = some e) :
    e.key = k ∧ make e.readAt k e.posts ∧ ∃ t, e.readAt ≤ t ∧ t ≤ s.now ∧ s.now < t + ttlMs := by
  unfold get at g
  cases f : s.log.find? (fun c : Nat × Slot K α => decide (c.2.key = k)) with
  | none => rw [f] at g; cases g
  | some c =>
    rw [f, Option.bind_some] at g
    split at g
    · next alive =>
      obtain rfl := Option.some.inj g
      have hk : c.2.key = k := of_decide_eq_true (List.find?_some (p := fun c : Nat × Slot K α => decide (c.2.key = k)) f)
      have := (provenance h).2 c (List.mem_of_find?_eq_some f)
      exact ⟨hk, hk ▸ this.1, c.1, this.2.1, this.2.2, alive⟩
    · cases g

/-- Reads do not extend an entry. If nothing is committed for 180 seconds, the key
is empty, however often it was read. -/
theorem reads_do_not_renew {s t : State K α} (h : Reach usable make s) (same : t.log = s.log)
    (later : s.now + ttlMs ≤ t.now) (k : K) : get t.log k t.now = none := by
  rw [same]
  cases g : get s.log k t.now with
  | none => rfl
  | some e =>
    unfold get at g
    cases f : s.log.find? (fun c : Nat × Slot K α => decide (c.2.key = k)) with
    | none => rw [f] at g; cases g
    | some c =>
      have := (provenance h).2 c (List.mem_of_find?_eq_some f)
      rw [f, Option.bind_some, ite_eq_right (by omega)] at g
      cases g

/-- After a commit, the next `GET` in its lifetime returns it. -/
theorem read_your_write (log : Log K α) (e : Slot K α) (t now : Nat) (h : now < t + ttlMs) :
    get ((t, e) :: log) e.key now = some e := by
  simp [get, h]

/-- A write to another key does not matter. -/
theorem other_key (log : Log K α) (e : Slot K α) (t now : Nat) {k : K} (h : e.key ≠ k) :
    get ((t, e) :: log) k now = get log k now := by
  simp [get, h]

end Redis

/-- **The newest request need not win.** One request reads at 0 ms and another at
20 ms. The first one's write ends last. At 50 ms the answer is the older one, and it
now lives until 180,040 ms. -/
theorem late_write_wins :
    ∃ s : State Unit Nat, Reach (fun _ => true) (fun t _ ps => ps = [t]) s ∧
      (∃ t, (t, ⟨(), 20, [20]⟩) ∈ s.log) ∧ get s.log () s.now = some ⟨(), 0, [0]⟩ ∧ s.now = 50 ∧
      get s.log () 180039 = some ⟨(), 0, [0]⟩ := by
  refine ⟨⟨50, [(40, ⟨(), 0, [0]⟩), (30, ⟨(), 20, [20]⟩)], []⟩, ?_, ⟨30, by simp⟩, rfl, rfl, rfl⟩
  have s1 := Reach.step (.start (usable := fun _ => true) (make := fun t (_ : Unit) ps => ps = [t]))
    (.miss _ (k := ()) rfl)
  have s2 := (s1.step (.wait _ 20)).step (.miss _ (k := ()) rfl)
  have s3 := (s2.step (.wait _ 10)).step (.commit _ [] [⟨(), 0, [0]⟩] ⟨(), 20, [20]⟩ rfl)
  exact ((s3.step (.wait _ 10)).step (.commit _ [] [] ⟨(), 0, [0]⟩ rfl)).step (.wait _ 10)

/-! ## 3. Served history -/

/-- `EntityIdType`, for the entries that Home Mixer writes. -/
inductive Module where
  | tweet | promoted | whoToFollow | prompt | annotation | frame | videoCarousel
  deriving DecidableEq, Repr

/-- `EntryWithItemIds`: its kind, and each `tweet_id` followed by `source_tweet_id`. -/
structure HEntry where
  module : Module
  ids : List UInt64 := []
  deriving DecidableEq, Repr

/-- One `ServedHistory` with the time in its key. -/
structure Record where
  time : Int
  entries : List HEntry
  deriving DecidableEq, Repr

def insertId (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ms => if n ≤ m then n :: m :: ms else m :: insertId n ms

/-- `build_post_entries`. A reply writes one entry for each ancestor too. -/
def postEntries (p : Entry.Post) : List HEntry :=
  let source := if p.retweetedTweetId = 0 then [] else [u64 p.retweetedTweetId]
  let shown := if p.ancestors = [] then [p.tweetId] else (p.ancestors ++ [p.tweetId]).foldr insertId []
  shown.map fun t => ⟨.tweet, u64 t :: source⟩

/-- `build_entries`. `ad` gives an ad's post. `recs` says whether Who to Follow has
an account to show. -/
def itemEntries (ad : String → UInt64) (recs : Bool) : Entry.Item → List HEntry
  | .post p => postEntries p
  | .ad s => [⟨.promoted, [ad s]⟩]
  | .whoToFollow b => if b && recs then [⟨.whoToFollow, []⟩] else []
  | .prompt _ => [⟨.prompt, []⟩]
  | .pushToHome p => [⟨.tweet, [u64 p.tweetId]⟩]
  | .frame f => if f.fetchRoute = "" then [] else [⟨.frame, []⟩]
  | .survey => [⟨.annotation, []⟩]
  | .carousel vs => if vs = [] then [] else
      [⟨.videoCarousel, vs.flatMap fun v => (postEntries { v with ancestors := [] }).flatMap (·.ids)⟩]
  | .unset => []

/-- UpdateServedHistorySideEffect: what it puts, if anything. -/
def record (ad : String → UInt64) (recs : Bool) (now : Int) (items : List Entry.Item) :
    Option Record :=
  let es := items.flatMap (itemEntries ad recs)
  if es = [] then none else some ⟨now, es⟩

/-- One partition (viewer, timeline type and platform), newest first. -/
abbrev Hist := List Record

/-- Manhattan `put`. The key is the request time, so an equal time is replaced. -/
def put (r : Record) : Hist → Hist
  | [] => [r]
  | x :: xs => if x.time < r.time then r :: x :: xs
      else if x.time = r.time then r :: xs else x :: put r xs

def delete (ts : List Int) (h : Hist) : Hist := h.filter fun x => !ts.contains x.time

/-- `SCAN_LIMIT`. -/
def scan (h : Hist) : Hist := h.take 100

def Record.ids (r : Record) : List UInt64 :=
  (r.entries.filter (·.module != .videoCarousel)).flatMap (·.ids)

def placeTime (r : Record) : List Record → List Record
  | [] => [r]
  | x :: xs => if r.time < x.time then x :: placeTime r xs else r :: x :: xs

/-- `recently_served_ids`. -/
def recentIds (now : Int) (minutes cap : Nat) (rs : List Record) : List UInt64 :=
  (((rs.filter fun r => decide (now - minutes * 60000 ≤ r.time)).foldr placeTime []).flatMap
    Record.ids).take cap

/-- `is_module_eligible`. -/
def eligible (rs : List Record) (m : Module) (interval now : Int) : Bool :=
  match ((rs.filter fun r => r.entries.any (·.module == m)).map (·.time)).max? with
  | none => true
  | some t => decide (interval ≤ now - t)

/-- TruncateServedHistorySideEffect: the times it deletes after reading `rs`. -/
def surplus (rs : List Record) : List Int := (rs.drop 50).map (·.time)

def Newest (h : Hist) : Prop := h.Pairwise fun a b => b.time < a.time

theorem mem_put {r x : Record} : ∀ {h : Hist}, Newest h →
    (x ∈ put r h ↔ x = r ∨ x ∈ h ∧ x.time ≠ r.time)
  | [], _ => by simp [put]
  | y :: ys, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    unfold put
    split
    · next lt =>
      have : x ∈ y :: ys → x.time ≠ r.time := fun hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := h1 x hx; omega
      rw [List.mem_cons (a := x) (b := r)]
      exact ⟨fun k => k.imp_right fun k => ⟨k, this k⟩, fun k => k.imp_right (·.1)⟩
    · split
      · next eq =>
        have : x ∈ ys → x.time ≠ r.time := fun hx => by have := h1 x hx; omega
        simp only [List.mem_cons]
        constructor
        · rintro (k | k)
          · exact .inl k
          · exact .inr ⟨.inr k, this k⟩
        · rintro (k | ⟨rfl | k, ne⟩)
          · exact .inl k
          · exact absurd eq ne
          · exact .inr k
      · next ge ne =>
        simp only [List.mem_cons, mem_put h2]
        constructor
        · rintro (rfl | k | ⟨k, n⟩)
          · exact .inr ⟨.inl rfl, ne⟩
          · exact .inl k
          · exact .inr ⟨.inr k, n⟩
        · rintro (k | ⟨rfl | k, n⟩)
          · exact .inr (.inl k)
          · exact .inl rfl
          · exact .inr (.inr ⟨k, n⟩)

theorem put_newest (r : Record) : ∀ {h : Hist}, Newest h → Newest (put r h)
  | [], _ => List.pairwise_singleton ..
  | y :: ys, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    unfold put
    split
    · next lt =>
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, hs⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact lt
      · have := h1 x hx; omega
    · split
      · next eq => exact List.pairwise_cons.2 ⟨fun x hx => by have := h1 x hx; omega, h2⟩
      · next ge ne =>
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, put_newest r h2⟩
        rcases (mem_put h2).1 hx with rfl | ⟨hx, -⟩
        · omega
        · exact h1 x hx

theorem newest_ext {a b : Hist} (ha : Newest a) (hb : Newest b) (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have nd {l : Hist} (hl : Newest l) : l.Nodup :=
    List.Pairwise.imp (R := fun a b : Record => b.time < a.time) (fun k e => by rw [e] at k; omega) hl
  exact ((List.perm_ext_iff_of_nodup (nd ha) (nd hb)).2 h).eq_of_pairwise
    (fun x y _ _ (h1 : y.time < x.time) (h2 : x.time < y.time) => by omega) ha hb

/-- **Writes of different requests commute.** Two responses with different request
times are both kept, in either order of arrival. -/
theorem puts_commute {a b : Record} (ne : a.time ≠ b.time) {h : Hist} (hs : Newest h) :
    put a (put b h) = put b (put a h) := by
  refine newest_ext (put_newest _ (put_newest _ hs)) (put_newest _ (put_newest _ hs)) fun x => ?_
  rw [mem_put (put_newest _ hs), mem_put (put_newest _ hs), mem_put hs, mem_put hs]
  constructor
  · rintro (rfl | ⟨rfl | ⟨k, n⟩, m⟩)
    · exact .inr ⟨.inl rfl, ne⟩
    · exact .inl rfl
    · exact .inr ⟨.inr ⟨k, m⟩, n⟩
  · rintro (rfl | ⟨rfl | ⟨k, n⟩, m⟩)
    · exact .inr ⟨.inl rfl, Ne.symm ne⟩
    · exact .inl rfl
    · exact .inr ⟨.inr ⟨k, m⟩, n⟩

/-- **Two requests in one millisecond do not.** The later write erases the other
response, although both writes succeed. -/
theorem same_time_overwrites {a b : Record} (eq : a.time = b.time) (ne : a ≠ b) {h : Hist}
    (hs : Newest h) : a ∈ put a h ∧ a ∉ put b (put a h) := by
  refine ⟨(mem_put hs).2 (.inl rfl), fun k => ?_⟩
  rcases (mem_put (put_newest _ hs)).1 k with k | ⟨-, k⟩
  · exact ne k
  · exact k eq

inductive Op where
  | put (r : Record)
  | delete (ts : List Int)

def apply (h : Hist) : Op → Hist
  | .put r => put r h
  | .delete ts => delete ts h

def Op.touches (t : Int) : Op → Prop
  | .put r => r.time = t
  | .delete ts => t ∈ ts

/-- A stored response stays, whatever other requests write or trim, until one of
them writes or deletes at its own time. -/
theorem record_survives {r : Record} : ∀ (ops : List Op) {h : Hist}, Newest h → r ∈ h →
    (∀ o ∈ ops, ¬o.touches r.time) → r ∈ ops.foldl apply h ∧ Newest (ops.foldl apply h)
  | [], _, hs, hr, _ => ⟨hr, hs⟩
  | o :: ops, h, hs, hr, no => by
    have o1 := no o List.mem_cons_self
    refine record_survives ops ?_ ?_ fun p hp => no p (List.mem_cons_of_mem _ hp)
    · cases o with
      | put x => exact put_newest x hs
      | delete ts => exact List.Pairwise.sublist List.filter_sublist hs
    · cases o with
      | put x => exact (mem_put hs).2 (.inr ⟨hr, fun e => o1 e.symm⟩)
      | delete ts => exact List.mem_filter.2 ⟨hr, by simpa [Op.touches] using o1⟩

theorem placed_id : ∀ {rs : List Record}, Newest rs → rs.foldr placeTime [] = rs
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.foldr_cons, placed_id h2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have := h1 y List.mem_cons_self
      exact ite_eq_right (by omega)

/-- What the next request learns, for a scan that arrives newest first. -/
theorem recent_split {now : Int} {minutes cap : Nat} {newer older : Hist} {r : Record}
    (hs : Newest (newer ++ r :: older)) (fresh : now - minutes * 60000 ≤ r.time)
    (reach : newer.length < 100) :
    ∃ rest, recentIds now minutes cap (scan (newer ++ r :: older)) =
      (newer.flatMap Record.ids ++ (r.ids ++ rest)).take cap := by
  obtain ⟨n, hn⟩ : ∃ n, 100 - newer.length = n + 1 := ⟨99 - newer.length, by omega⟩
  have cut : scan (newer ++ r :: older) = newer ++ r :: older.take n := by
    rw [scan, List.take_append, List.take_of_length_le (by omega), hn, List.take_succ_cons]
  have hs' : Newest (newer ++ r :: older.take n) := by
    rw [← cut]; exact List.Pairwise.sublist (List.take_sublist ..) hs
  have keep : (newer ++ r :: older.take n).filter (fun x => decide (now - minutes * 60000 ≤ x.time)) =
      newer ++ r :: (older.take n).filter (fun x => decide (now - minutes * 60000 ≤ x.time)) := by
    rw [List.filter_append, List.filter_cons_of_pos (by simpa using fresh), List.filter_eq_self.2]
    intro x hx
    have := (List.pairwise_append.1 hs').2.2 x hx r List.mem_cons_self
    simp only [decide_eq_true_eq]; omega
  refine ⟨((older.take n).filter fun x => decide (now - minutes * 60000 ≤ x.time)).flatMap Record.ids, ?_⟩
  rw [recentIds, cut, keep, placed_id (by rw [← keep]; exact List.Pairwise.sublist List.filter_sublist hs'),
    List.flatMap_append, List.flatMap_cons]

/-- **The served-history contract.** A stored response is known to the next request
if it is recent enough, fewer than 100 responses are newer, and its IDs fit in the
cap after theirs. -/
theorem served_ids_known {now : Int} {minutes cap : Nat} {newer older : Hist} {r : Record}
    (hs : Newest (newer ++ r :: older)) (fresh : now - minutes * 60000 ≤ r.time)
    (reach : newer.length < 100)
    (fits : (newer.flatMap Record.ids).length + r.ids.length ≤ cap) :
    ∀ i ∈ r.ids, i ∈ recentIds now minutes cap (scan (newer ++ r :: older)) := by
  obtain ⟨rest, e⟩ := recent_split (cap := cap) hs fresh reach
  intro i hi
  rw [e, ← List.append_assoc, List.take_append, List.take_of_length_le (by simpa using fits)]
  exact List.mem_append_left _ (List.mem_append_right _ hi)

/-- **The cap is on IDs, not on responses.** Once newer responses hold `cap` IDs,
nothing in the answer depends on this one, though it is stored and recent. -/
theorem served_ids_forgotten {now : Int} {minutes cap : Nat} {newer older : Hist} {r : Record}
    (hs : Newest (newer ++ r :: older)) (fresh : now - minutes * 60000 ≤ r.time)
    (reach : newer.length < 100) (full : cap ≤ (newer.flatMap Record.ids).length) :
    recentIds now minutes cap (scan (newer ++ r :: older)) = (newer.flatMap Record.ids).take cap := by
  obtain ⟨rest, e⟩ := recent_split (cap := cap) hs fresh reach
  rw [e, List.take_append_of_le_length full]

/-- A module is held back while a record of it is in the scan and recent. -/
theorem fatigue_holds {rs : List Record} {r : Record} {m : Module} {interval now : Int}
    (hr : r ∈ rs) (hm : r.entries.any (·.module == m) = true) (soon : now - r.time < interval) :
    eligible rs m interval now = false := by
  have mem : r.time ∈ (rs.filter fun r => r.entries.any (·.module == m)).map (·.time) :=
    List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hm⟩, rfl⟩
  unfold eligible
  cases e : ((rs.filter fun r => r.entries.any (·.module == m)).map (·.time)).max? with
  | none => rw [List.max?_eq_none_iff] at e; rw [e] at mem; cases mem
  | some t =>
    have := (List.max?_eq_some_iff.1 e).2 _ mem
    simp only [decide_eq_false_iff_not]; omega

/-- Trimming spares the 50 newest responses that were read, and every newer one. -/
theorem trim_spares {read h : Hist} (hs : Newest read) {x : Record} (hx : x ∈ h)
    (new : x ∈ read.take 50 ∨ ∀ y ∈ read, y.time < x.time) : x ∈ delete (surplus read) h := by
  refine List.mem_filter.2 ⟨hx, ?_⟩
  simp only [surplus, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map,
    not_exists, not_and]
  intro y hy e
  rcases new with k | k
  · have hs : Newest (read.take 50 ++ read.drop 50) := by rwa [List.take_append_drop]
    have := (List.pairwise_append.1 hs).2.2 x k y hy
    omega
  · have := k y (List.mem_of_mem_drop hy); omega

/-- One request a minute. Request 0 shows Who to Follow and the others one post. Each
request reads, trims what it read and writes its own record. -/
def minutely : Nat → Hist
  | 0 => put ⟨0, [⟨.tweet, [1]⟩, ⟨.whoToFollow, []⟩]⟩ []
  | n + 1 => put ⟨60000 * (n + 1), [⟨.tweet, [1]⟩]⟩ (delete (surplus (scan (minutely n))) (minutely n))

/-- **Trimming can end a pause early.** Who to Follow is meant to wait 30 hours. All
writes succeed here, and after 52 minutes it may be shown again. -/
theorem fatigue_lost :
    eligible (scan (minutely 50)) .whoToFollow (30 * 3600000) (60000 * 51) = false ∧
    eligible (scan (minutely 51)) .whoToFollow (30 * 3600000) (60000 * 52) = true := by
  decide +kernel

/-! ## 4. The other state that a later request reads -/

/-- UpdatePastRequestTimestampsSideEffect: the list it puts, from the list it read. -/
def stamps (now : Int) (prior : List Int) : List Int := (now :: prior).take 10

/-- **A lost update.** In sequence both times are stored. If both requests read before
either writes, only the last write is left. Nothing else in the release reads them. -/
theorem overlapping_stamps_lose_one (prior : List Int) {a b : Int} (ne : a ≠ b) (new : a ∉ prior) :
    a ∈ stamps b (stamps a prior) ∧ a ∉ stamps b prior := by
  refine ⟨by simp [stamps], fun h => ?_⟩
  rcases List.mem_cons.1 (List.mem_of_mem_take h) with h | h
  · exact ne h
  · exact new h

/-- `fatigued` in frames/catalog.rs, for the key that a served frame writes. `none` is
a failed read. -/
def frameHidden (stored : Option (Option Int)) (now : Int) : Bool :=
  match stored with
  | none => true
  | some e => e.any fun t => decide (now < t)

/-- A served frame is hidden for exactly its window, and also when the read fails. A
lost write leaves whatever was stored before. -/
theorem frame_window (shown window now : Int) :
    (frameHidden (some (some (shown + window))) now = true ↔ now < shown + window) ∧
    frameHidden none now = true ∧ frameHidden (some none) now = false := by
  simp [frameHidden]

/-- `DEVICE_ACCOUNT_REFRESH_MS` and `DEVICE_ACCOUNTS_WINDOW_MS`. -/
def refreshMs : Int := 6 * 60 * 60 * 1000
def windowMs : Int := 48 * 60 * 60 * 1000

/-- RecordDeviceAccountSideEffect: the account's stored time after a request at `now`,
if the write succeeds. -/
def seenAfter (stored : Option Int) (now : Int) : Int :=
  match stored with
  | some t => if now - t < refreshMs then t else now
  | none => now

/-- A skipped refresh is safe for 42 hours. After that a request can miss an account
that used the device less than 48 hours ago. -/
theorem device_account_visible (stored : Option Int) (used now : Int) (h : now ≤ used + (windowMs - refreshMs)) :
    now - windowMs ≤ seenAfter stored used := by
  unfold windowMs refreshMs seenAfter at *
  cases stored with
  | none => dsimp only; omega
  | some t => dsimp only; split <;> (unfold refreshMs at *; omega)

theorem device_account_missed :
    ∃ stored used now, now < used + windowMs ∧ seenAfter (some stored) used < now - windowMs :=
  ⟨0, refreshMs - 1, windowMs + 1, by decide, by decide⟩

/-! ## 5. The returned response -/

/-- The mutable state that a response query shares with its side effects: write-once
cells (`OnceLock`) and append-only lists (`Mutex<Vec>`). -/
structure Shared (V : Type) where
  once : Nat → Option V := fun _ => none
  list : Nat → List V := fun _ => []

/-- All that the shared types allow. `outside` is a call to another service. -/
inductive Act (V : Type) where
  | outside
  | set (cell : Nat) (v : V)
  | extend (cell : Nat) (vs : List V)

def act {V : Type} (m : Shared V) : Act V → Shared V
  | .outside => m
  | .set c v => { m with once := fun i => if i = c then (m.once i).or (some v) else m.once i }
  | .extend c vs => { m with list := fun i => if i = c then m.list i ++ vs else m.list i }

/-- What the server returns: the posts it owns, and what it reads from the carousel
cell when it builds the reply. The side effects got a clone of the posts. -/
def reply {C V : Type} (posts : List C) (carousel : Nat) (m : Shared V) : List C × Option V :=
  (posts, m.once carousel)

/-- Only an empty cell can change, and only by a `set` on it. -/
theorem once_stable {V : Type} (c : Nat) : ∀ (acts : List (Act V)) (m : Shared V),
    ((m.once c).isSome = true ∨ ∀ v, .set c v ∉ acts) → (acts.foldl act m).once c = m.once c
  | [], _, _ => rfl
  | a :: acts, m, h => by
    have one : (act m a).once c = m.once c := by
      cases a with
      | outside => rfl
      | extend => rfl
      | set d v =>
        simp only [act]
        split
        · next e =>
          subst e
          rcases h with h | h
          · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
            rw [hw]; rfl
          · exact absurd List.mem_cons_self (h v)
        · rfl
    rw [List.foldl_cons, once_stable c acts _ (one ▸ h.imp_right fun k v hv =>
      k v (List.mem_cons_of_mem _ hv)), one]

/-- **No side effect changes the reply.** They start before the server reads the
carousel cell. The reply is the same wherever its read falls among their actions, if
the filter filled the cell or no side effect sets it. The check finds no such `set`. -/
theorem reply_unchanged {C V : Type} (posts : List C) (c : Nat) (m : Shared V) (acts : List (Act V))
    (h : (m.once c).isSome = true ∨ ∀ v, .set c v ∉ acts) (n : Nat) :
    reply posts c ((acts.take n).foldl act m) = reply posts c m := by
  unfold reply
  rw [once_stable c _ m (h.imp_right fun k v hv => k v (List.mem_of_mem_take hv))]

/-- The condition is needed. The types alone would let a side effect fill an empty
carousel before the server reads it. -/
theorem empty_cell_is_exposed : ∃ (m : Shared Nat) (acts : List (Act Nat)),
    reply [()] 0 (acts.foldl act m) ≠ reply [()] 0 m :=
  ⟨{}, [.set 0 7], by simp [reply, act]⟩

/-! ## 6. From one request to the next -/

/-- The scored candidates of phoenix_candidate_pipeline.rs. -/
def scored (cfg : Config) (s : FilterComposition.Services) (a : Answers) (q : Entry.Query) : List Cand :=
  FilterComposition.scoreAll s FilterComposition.phoenixScorers (innerQuery cfg a q)
    (survivors phoenixPre (innerQuery cfg a q) (hydrated cfg a q))

/-- What is left of the selected posts after the last filter, before the cut to 35. -/
def finalists (cfg : Config) (s : FilterComposition.Services) (a : Answers) (q : Entry.Query) : List Cand :=
  survivors phoenixPost (innerQuery cfg a q) (FilterComposition.hydrateAll s
    FilterComposition.phoenixLate (innerQuery cfg a q)
    (FilterComposition.topKSelect s (innerQuery cfg a q) (scored cfg s a q)))

/-- `SideEffectInput`: the returned posts, then `non_selected_candidates`. Posts that a
filter removed are in neither list. -/
def handed (cfg : Config) (s : FilterComposition.Services) (a : Answers) (q : Entry.Query) : List Cand :=
  (finalists cfg s a q).take XFilters.resultSize ++
    (FilterComposition.unselected s (innerQuery cfg a q) (scored cfg s a q) ++
      (finalists cfg s a q).drop XFilters.resultSize)

/-- The writer gets the posts that the response is built from. -/
theorem handed_response (cfg : Config) (s : FilterComposition.Services) (blend) (hb)
    (a : Answers) (q : Entry.Query) :
    ∃ others, handed cfg s a q = innerPosts cfg (RequestFlow.published s blend hb) a q ++ others :=
  ⟨_, rfl⟩

def jsonNumber : Option F64 → Option F64
  | some (.fin r) => some (.fin r)
  | _ => none

/-- JSON and back. `post_engagement_counts` is skipped, and serde_json writes a number
that is not finite as `null`. -/
def stored (c : Cand) : Cand :=
  { c with reports := none, notInterested := none
           score := jsonNumber c.score, openScore := jsonNumber c.openScore, aspect := jsonNumber c.aspect }

/-- What a request without a usable cache asks Redis to store. -/
def payload (cfg : Config) (W : Writer Cand) (s : FilterComposition.Services) (a : Answers)
    (q : Entry.Query) : List Cand := (toCache W (handed cfg s a q)).map stored

theorem scored_settled (cfg : Config) (s : FilterComposition.Services) (a : Answers) (q : Entry.Query) :
    (scored cfg s a q).map settled = (survivors phoenixPre (innerQuery cfg a q) (hydrated cfg a q)).map settled :=
  FilterComposition.score_view s _ FilterComposition.phoenix_scorers_keep _ _

theorem unselected_settled (s : FilterComposition.Services) (q : XFilters.Query) (xs : List Cand) :
    (((FilterComposition.pool s q xs).take FilterComposition.topK ++
      FilterComposition.unselected s q xs).map settled).Perm (xs.map settled) := by
  have h : (((FilterComposition.pool s q xs).take FilterComposition.topK ++
      FilterComposition.unselected s q xs).map settled) =
      (FilterComposition.pool s q xs ++ xs.filter (FilterComposition.carouselOnly s q)).map settled := by
    rw [FilterComposition.unselected, ← List.append_assoc, List.take_append_drop, List.map_append,
      List.map_append, List.map_map]
    rfl
  rw [h]
  refine List.Perm.map _ (((FilterComposition.ranked_perm s _).append_right _).trans ?_)
  exact List.perm_append_comm.trans (List.filter_append_perm _ xs)

theorem finalists_settled {cfg : Config} {s : FilterComposition.Services} {a : Answers} {q : Entry.Query}
    {c : Cand} (h : c ∈ finalists cfg s a q) : ∃ x ∈ scored cfg s a q, settled x = settled c := by
  obtain ⟨x, hx, e⟩ := XFilters.survivor_mem id XFilters.phoenix_post_conserves h
  obtain rfl : x = c := e
  have k := List.mem_map_of_mem (f := settled) hx
  rw [FilterComposition.hydrate_view s _ FilterComposition.phoenix_late_keep] at k
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 k
  obtain ⟨z, hz, ez⟩ := (FilterComposition.top_k_selects s (innerQuery cfg a q)).mem hy
  exact ⟨z, hz, ez.trans ey⟩

/-- Every post that the writer gets passed the filters before scoring. -/
theorem handed_hydrated {cfg : Config} {s : FilterComposition.Services} {a : Answers} {q : Entry.Query}
    {c : Cand} (h : c ∈ handed cfg s a q) : ∃ x ∈ hydrated cfg a q, settled x = settled c := by
  have key : ∃ x ∈ scored cfg s a q, settled x = settled c := by
    rcases List.mem_append.1 h with h | h
    · exact finalists_settled (List.mem_of_mem_take h)
    · rcases List.mem_append.1 h with h | h
      · have k := (unselected_settled s (innerQuery cfg a q) (scored cfg s a q)).mem_iff.1
          (List.mem_map_of_mem (f := settled) (List.mem_append_right _ h))
        obtain ⟨x, hx, e⟩ := List.mem_map.1 k
        exact ⟨x, hx, e⟩
      · exact finalists_settled (List.mem_of_mem_drop h)
  obtain ⟨x, hx, e⟩ := key
  have k := List.mem_map_of_mem (f := settled) hx
  rw [scored_settled] at k
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 k
  obtain ⟨z, hz, ez⟩ := XFilters.survivor_mem strip XFilters.phoenix_pre_conserves hy
  exact ⟨z, hz, ((congrArg settled ez : settled (strip z) = settled (strip y)).trans ey).trans e⟩

/-- **The stored in-network flag is the writer's follow list.** -/
theorem payload_flag {cfg : Config} {W : Writer Cand} {s : FilterComposition.Services} {a : Answers}
    {q : Entry.Query} (fresh : hasCached cfg a q = false) (known : ∀ x ∈ retrieved cfg a q, x.author ≠ 0)
    {c : Cand} (h : c ∈ payload cfg W s a q) :
    c.inNetwork = some (follows (innerQuery cfg a q) c.author) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  obtain ⟨x, hx, e⟩ := handed_hydrated (toCache_mem hd).1
  obtain ⟨y, hy, -, k, net⟩ := RequestFlow.hydrated_fresh fresh hx
  have e1 : x.inNetwork = d.inNetwork := (congrArg Cand.inNetwork e :)
  have e2 : x.author = d.author := (congrArg Cand.author e :)
  show d.inNetwork = some (follows _ d.author)
  rw [← e1, net, ← e2, k (known y hy)]

/-- A returned post of a request that used the cache is a stored post, with its stored
author and in-network flag. -/
theorem from_cache {cfg : Config} {a : Answers} {q : Entry.Query} {b : Entry.Post}
    (h : From cfg a q b) (hc : hasCached cfg a q = true) :
    ∃ x ∈ cachedPosts cfg a q, b.tweetId = x.id.toNat ∧ b.authorId = x.author.toNat ∧
      b.inNetwork = x.inNetwork.getD false := by
  obtain ⟨y, ⟨-, w, hw, e⟩, rfl⟩ := h
  obtain ⟨x, hx, k⟩ := RequestFlow.hydrated_cached hc hw
  obtain ⟨s, h1, h2, xs, h3, h4⟩ := Retrieval.Pipeline.mem_fetch.1 hx
  have hs : s ∈ Retrieval.Pipeline.sourceOrder.filter
    (Retrieval.Pipeline.enabled (RequestFlow.flags cfg a q)) := List.mem_filter.2 ⟨h1, h2⟩
  rw [Retrieval.Pipeline.cached_request_only_reads_cache (f := RequestFlow.flags cfg a q) hc,
    List.mem_singleton] at hs
  subst hs
  cases h3
  refine ⟨x, h4, ?_, ?_, ?_⟩
  · have : x.id = y.id := (congrArg Cand.id k :).trans (congrArg Cand.id e :)
    rw [this]; rfl
  · have : x.author = y.author := (congrArg Cand.author k :).trans (congrArg Cand.author e :)
    rw [this]; rfl
  · have : x.inNetwork = y.inNetwork := (congrArg Cand.inNetwork k :).trans (congrArg Cand.inNetwork e :)
    rw [this]; rfl

/-- Without the cache the flag is this request's own follow list. -/
theorem from_fresh {cfg : Config} {a : Answers} {q : Entry.Query} {b : Entry.Post}
    (h : From cfg a q b) (hc : hasCached cfg a q = false)
    (known : ∀ x ∈ retrieved cfg a q, x.author ≠ 0) :
    b.inNetwork = follows (innerQuery cfg a q) (u64 b.authorId) := by
  obtain ⟨y, ⟨-, w, hw, e⟩, rfl⟩ := h
  obtain ⟨x, hx, -, k, net⟩ := RequestFlow.hydrated_fresh hc hw
  have e1 : w.inNetwork = y.inNetwork := (congrArg Cand.inNetwork e :)
  have e2 : w.author = y.author := (congrArg Cand.author e :)
  show y.inNetwork.getD false = follows _ (u64 y.author.toNat)
  rw [RequestFlow.u64_toNat, ← e1, net, ← e2, k (known x hx)]
  rfl

theorem follows_iff {cfg : Config} {a : Answers} {q : Entry.Query} {u : UInt64} :
    follows (innerQuery cfg a q) u = true ↔ u = u64 q.userId ∨ u ∈ followedIds a := by
  have e : (innerQuery cfg a q).user = u64 q.userId := rfl
  have f : (innerQuery cfg a q).followed = a.followed.getD [] := rfl
  rw [follows, e, f, ← followedIds]
  simp

/-- What a request at time `t` may store under `k`, when `F t` is the follow list at
`t`. A failed load gives an empty list. -/
def Fills (K : Entry.Query → α) (F : Nat → List Int64) (cfg : Config) (W : Writer Cand)
    (s : FilterComposition.Services) (user : Nat) (t : Nat) (k : α) (ps : List Cand) : Prop :=
  ∃ a q, k = K q ∧ q.userId = user ∧ hasCached cfg a q = false ∧
    (∀ x ∈ retrieved cfg a q, x.author ≠ 0) ∧ (a.followed = some (F t) ∨ a.followed = none) ∧
    ps = payload cfg W s a q

/-- **The temporal contract.** `F` is the viewer's follow list over time, and any
number of requests ran before. If this request reads the cache at `S.now`, a post
marked in-network is by an account that the viewer followed at some earlier `t`. The
write of the request that read at `t` ended less than 180 seconds ago. -/
theorem flag_lags_follow_list {α : Type} [DecidableEq α] {K : Entry.Query → α} {F : Nat → List Int64}
    {cfg : Config} {W : Writer Cand} {s : FilterComposition.Services} {user : Nat}
    {usable : List Cand → Bool} {S : State α Cand} (run : Reach usable (Fills K F cfg W s user) S)
    {a : Answers} {q : Entry.Query}
    (read : a.cached = some ((get S.log (K q) S.now).elim [] (·.posts)))
    (hc : hasCached cfg a q = true) {b : Entry.Post} (h : From cfg a q b) (net : b.inNetwork = true) :
    ∃ t written, t ≤ written ∧ written ≤ S.now ∧ S.now < written + 180000 ∧
      (u64 b.authorId = u64 user ∨ u64 b.authorId ∈ (F t).map Int64.toUInt64) := by
  obtain ⟨x, hx, -, ha, hn⟩ := from_cache h hc
  have hx : x ∈ (get S.log (K q) S.now).elim [] (·.posts) := by
    unfold cachedPosts at hx
    dsimp only at hx
    split at hx
    · rw [read] at hx; exact hx
    · cases hx
  cases g : get S.log (K q) S.now with
  | none => rw [g] at hx; cases hx
  | some e =>
    rw [g] at hx
    obtain ⟨-, ⟨a', q', -, hu, fresh, known, hf, hp⟩, w, h1, h2, h3⟩ := answer_origin run g
    refine ⟨e.readAt, w, h1, h2, h3, ?_⟩
    have hx : x ∈ e.posts := hx
    have flag := payload_flag fresh known (hp ▸ hx)
    rw [hn, flag] at net
    have := follows_iff.1 (net : follows _ _ = true)
    rw [ha, RequestFlow.u64_toNat]
    rcases this with k | k
    · exact .inl (hu ▸ k)
    · right
      rcases hf with hf | hf <;> rw [followedIds, hf] at k
      · exact k
      · cases k

/-- **Exactly when a flag is stale.** The previous request stored its posts and this one
used them. A returned post is marked in-network although this request's follow list
lacks its author if and only if the previous request's follow list had the author. -/
theorem stale_iff {cfg : Config} {W : Writer Cand} {s : FilterComposition.Services}
    {a₁ a₂ : Answers} {q₁ q₂ : Entry.Query} (fresh : hasCached cfg a₁ q₁ = false)
    (known : ∀ x ∈ retrieved cfg a₁ q₁, x.author ≠ 0)
    (read : a₂.cached = some (payload cfg W s a₁ q₁)) (hc : hasCached cfg a₂ q₂ = true)
    {b : Entry.Post} (h : From cfg a₂ q₂ b) (other : u64 b.authorId ≠ u64 q₁.userId) :
    (b.inNetwork = true ∧ u64 b.authorId ∉ followedIds a₂) ↔
      (u64 b.authorId ∈ followedIds a₁ ∧ u64 b.authorId ∉ followedIds a₂) := by
  obtain ⟨x, hx, -, ha, hn⟩ := from_cache h hc
  have hx : x ∈ payload cfg W s a₁ q₁ := by
    unfold cachedPosts at hx
    dsimp only at hx
    split at hx
    · rw [read] at hx; exact hx
    · cases hx
  have e : b.inNetwork = follows (innerQuery cfg a₁ q₁) (u64 b.authorId) := by
    rw [hn, payload_flag fresh known hx, ha, RequestFlow.u64_toNat]; rfl
  rw [e, follows_iff]
  exact and_congr_left fun _ => ⟨fun k => k.resolve_left other, .inr⟩

/-- A request that does not use the cache has no stale flag. -/
theorem fresh_not_stale {cfg : Config} {a : Answers} {q : Entry.Query} {b : Entry.Post}
    (h : From cfg a q b) (hc : hasCached cfg a q = false)
    (known : ∀ x ∈ retrieved cfg a q, x.author ≠ 0) (net : b.inNetwork = true) :
    u64 b.authorId = u64 q.userId ∨ u64 b.authorId ∈ followedIds a :=
  follows_iff.1 ((from_fresh h hc known).symm.trans net)

/-! ## 7. One author cannot fill the cache -/

theorem hydrated_authors {cfg : Config} {a : Answers} {q : Entry.Query}
    (known : ∀ x ∈ retrieved cfg a q, x.author ≠ 0) :
    ((hydrated cfg a q).map Cand.author).Sublist ((retrieved cfg a q).map Cand.author) := by
  have tr : RequestFlow.Tracks (fun x c => x.author ≠ 0 → c.author = x.author)
      (retrieved cfg a q) (hydrated cfg a q) := by
    refine RequestFlow.fold_tracks _ _ _ ?_ fun i c hi => ⟨c, hi, fun _ => rfl⟩
    intro g hg x c v e nz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    exact ((RequestFlow.write_author i c v).2 (e nz ▸ nz)).trans (e nz)
  have : (hydrated cfg a q).map Cand.author =
      ((retrieved cfg a q).map Cand.author).take (hydrated cfg a q).length := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_take, List.getElem?_map, List.getElem?_map]
    split
    · next lt =>
      obtain ⟨x, hx, k⟩ := tr i _ (List.getElem?_eq_getElem lt)
      rw [List.getElem?_eq_getElem lt, hx, Option.map_some, Option.map_some,
        k (known x (List.mem_of_getElem? hx))]
    · next ge => rw [List.getElem?_eq_none (by omega)]; rfl
  rw [this]
  exact List.take_sublist ..

/-- With the carousel off, as published, the writer gets each candidate at most once. -/
theorem handed_once {cfg : Config} {s : FilterComposition.Services} {a : Answers} {q : Entry.Query}
    (off : XFilters.carouselEnabled (innerQuery cfg a q) = false) :
    ∃ rest, ((handed cfg s a q).map settled ++ rest).Perm
      ((survivors phoenixPre (innerQuery cfg a q) (hydrated cfg a q)).map settled) := by
  let i := innerQuery cfg a q
  let top := (FilterComposition.pool s i (scored cfg s a q)).take FilterComposition.topK
  have sel : FilterComposition.topKSelect s i (scored cfg s a q) = top := by
    simp only [FilterComposition.topKSelect, FilterComposition.extraVideos, i, off]
    exact List.append_nil _
  obtain ⟨gone, hg⟩ : ∃ gone, ((finalists cfg s a q).map settled ++ gone).Perm (top.map settled) := by
    have p := XFilters.runner_conserves id phoenixPost i (FilterComposition.hydrateAll s
      FilterComposition.phoenixLate i top) XFilters.phoenix_post_conserves
    rw [List.map_id, List.map_id] at p
    refine ⟨((XFilters.runFilters phoenixPost i (FilterComposition.hydrateAll s
      FilterComposition.phoenixLate i top)).2).map settled, ?_⟩
    have := p.map settled
    rw [List.map_append, FilterComposition.hydrate_view s _ FilterComposition.phoenix_late_keep] at this
    have e : finalists cfg s a q = (XFilters.runFilters phoenixPost i (FilterComposition.hydrateAll s
      FilterComposition.phoenixLate i top)).1 := by
      unfold finalists; rw [sel]; rfl
    rw [e]; exact this
  refine ⟨gone, ?_⟩
  rw [← scored_settled (s := s)]
  refine List.Perm.trans ?_ (unselected_settled s i (scored cfg s a q))
  have two := List.map_append (f := settled) (l₁ := (FilterComposition.pool s i (scored cfg s a q)).take
    FilterComposition.topK) (l₂ := FilterComposition.unselected s i (scored cfg s a q))
  rw [two, handed, List.map_append]
  refine List.Perm.trans ?_ (hg.append_right _)
  have cut := congrArg (List.map settled) (List.take_append_drop XFilters.resultSize (finalists cfg s a q))
  rw [List.map_append] at cut
  rw [← cut, List.map_append]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  exact (List.perm_append_comm_assoc ..).trans
    (.append_left _ (List.perm_append_comm.trans (.refl _)))

theorem payload_author_count (cfg : Config) (W : Writer Cand) (s : FilterComposition.Services)
    {a : Answers} {q : Entry.Query} (known : ∀ x ∈ retrieved cfg a q, x.author ≠ 0)
    (off : XFilters.carouselEnabled (innerQuery cfg a q) = false) (u : UInt64) :
    ((payload cfg W s a q).map Cand.author).count u ≤ ((retrieved cfg a q).map Cand.author).count u := by
  obtain ⟨r1, h1⟩ := toCache_perm W (handed cfg s a q)
  obtain ⟨r2, h2⟩ := handed_once (s := s) off
  have p := XFilters.runner_conserves strip phoenixPre (innerQuery cfg a q) (hydrated cfg a q)
    XFilters.phoenix_pre_conserves
  have a1 : (payload cfg W s a q).map Cand.author = (toCache W (handed cfg s a q)).map Cand.author := by
    rw [payload, List.map_map]; rfl
  have a2 := (h1.map Cand.author).count_eq u
  have a3 := (h2.map Cand.author).count_eq u
  have a4 := (p.map Cand.author).count_eq u
  have a5 := (hydrated_authors known).count_le u
  have e : ∀ xs : List Cand, (xs.map settled).map Cand.author = xs.map Cand.author := fun xs => by
    rw [List.map_map]; rfl
  have e' : ∀ xs : List Cand, (xs.map strip).map Cand.author = xs.map Cand.author := fun xs => by
    rw [List.map_map]; rfl
  rw [List.map_append, List.count_append] at a2 a3
  rw [e, e] at a3
  rw [e', e', List.map_append, List.count_append] at a4
  have a6 : (survivors phoenixPre (innerQuery cfg a q) (hydrated cfg a q)) =
    (XFilters.runFilters phoenixPre (innerQuery cfg a q) (hydrated cfg a q)).1 := rfl
  rw [a1]
  rw [a6] at a3
  omega

theorem retrieved_in_network {cfg : Config} {a : Answers} {q : Entry.Query}
    (fresh : hasCached cfg a q = false) (on : q.inNetworkOnly = true) {xs : List Cand}
    (thunder : a.source .thunder (innerQuery cfg a q) = .ok xs) : retrieved cfg a q = xs := by
  have k := Retrieval.Pipeline.in_network_request_only_reads_thunder (f := RequestFlow.flags cfg a q) on fresh
  rw [retrieved, Retrieval.Pipeline.fetch, k]
  simp [RequestFlow.answer, thunder]

/-- **At most 80 stored posts by one author**, for a request that reads only the
modelled Thunder service, with the video carousel off as published. -/
theorem cached_author_cap {cfg : Config} (W : Writer Cand) (s : FilterComposition.Services)
    {a : Answers} {q : Entry.Query} (fresh : hasCached cfg a q = false) (on : q.inNetworkOnly = true)
    (off : XFilters.carouselEnabled (innerQuery cfg a q) = false) {xs : List Cand}
    (thunder : a.source .thunder (innerQuery cfg a q) = .ok xs)
    {E : InNetwork.Env} {w : InNetwork.World} (hw : InNetwork.Reach E w) {now : Int}
    {r : InNetwork.Request} (feed : r.video = false) (h0 : 0 ∉ r.following) {r₁ r₂ : Nat}
    {out : List Retrieval.Thunder.Post} (h : InNetwork.Replies {} w.store now E.ret r r₁ r₂ out)
    (small : ∀ p ∈ out, p.author < 2 ^ 64) (same : xs.map Cand.author = out.map (u64 ·.author))
    (u : UInt64) : ((payload cfg W s a q).map Cand.author).count u ≤ 80 := by
  have e := retrieved_in_network fresh on thunder
  have back : ∀ p ∈ out, (u64 p.author).toNat = p.author := fun p hp =>
    Nat.mod_eq_of_lt (small p hp)
  have known : ∀ x ∈ retrieved cfg a q, x.author ≠ 0 := by
    intro x hx zero
    rw [e] at hx
    have m := List.mem_map_of_mem (f := Cand.author) hx
    rw [same, zero] at m
    obtain ⟨p, hp, k⟩ := List.mem_map.1 m
    have := (InNetwork.reply_sound hw h0 h).2.2 p hp
    have z : p.author = 0 := by rw [← back p hp, k]; rfl
    exact h0 (z ▸ this.1.followed)
  refine Nat.le_trans (payload_author_count cfg W s known off u) ?_
  rw [e, same]
  have cap := InNetwork.reply_per_author hw h0 h u.toNat
  rw [feed] at cap
  refine Nat.le_trans ?_ cap
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  refine Nat.le_of_eq (congrArg List.length (List.filter_congr fun p hp => ?_))
  have b := back p hp
  rw [Bool.eq_iff_iff, Function.comp, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun k => by rw [← b, k], fun k => by rw [k]; exact UInt64.ofNat_toNat⟩

theorem length_by_author {n : Nat} : ∀ (as : List UInt64) (xs : List UInt64),
    (∀ u, xs.count u ≤ n) → (∀ x ∈ xs, x ∈ as) → xs.length ≤ n * as.length
  | [], xs, _, h => by
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (h x List.mem_cons_self) (by simp)
  | a :: as, xs, cap, h => by
    have ih := length_by_author as (xs.filter (· != a))
      (fun u => Nat.le_trans (List.filter_sublist.count_le u) (cap u)) fun x hx => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
        exact (List.mem_cons.1 (h x h1)).resolve_left (by simpa using h2)
    have split := (List.filter_append_perm (· == a) xs).length_eq
    have k := cap a
    rw [List.count_eq_countP, List.countP_eq_length_filter] at k
    rw [List.length_append] at split
    have e : xs.filter (fun x => !(x == a)) = xs.filter (· != a) := rfl
    rw [e] at split
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- **The one-author cache is not such a request's work.** If each author has at most
80 stored posts, then 500 posts need seven authors. -/
theorem usable_needs_seven_authors {only : Cand → Bool} {ps : List Cand}
    (cap : ∀ u, (ps.map Cand.author).count u ≤ 80)
    (usable : RequestFlow.cacheThreshold ≤ ps.countP (!only ·)) {as : List UInt64}
    (all : ∀ x ∈ ps, x.author ∈ as) : 7 ≤ as.length := by
  have h1 := length_by_author as (ps.map Cand.author) cap fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact all c hc
  have h2 := List.countP_le_length (p := (!only ·)) (l := ps)
  rw [List.length_map] at h1
  unfold RequestFlow.cacheThreshold at usable
  omega

/-- The cache of `RequestFlow.cached_unfollowed_author` breaks the cap. -/
theorem one_author_cache_breaks_cap :
    (RequestFlow.stored.map Cand.author).count 1 = 500 := by decide +kernel

/-! ## 8. Served history and the next response -/

theorem mem_insertId {n x : Nat} : ∀ {ms : List Nat}, x ∈ insertId n ms ↔ x = n ∨ x ∈ ms
  | [] => by simp [insertId]
  | m :: ms => by
    unfold insertId
    split
    · simp
    · simp only [List.mem_cons, mem_insertId (ms := ms)]
      exact ⟨fun h => h.elim (.inr ∘ .inl) (Or.imp_right .inr),
        fun h => h.elim (.inr ∘ .inl) (Or.imp_right .inr)⟩

theorem mem_foldr_insertId {x : Nat} : ∀ {ms : List Nat}, x ∈ ms.foldr insertId [] ↔ x ∈ ms
  | [] => .rfl
  | m :: ms => by
    rw [List.foldr_cons, mem_insertId, mem_foldr_insertId, List.mem_cons]

/-- Every post in a response is in the record that the response writes. -/
theorem record_has_posts {ad : String → UInt64} {recs : Bool} {now : Int} {items : List Entry.Item}
    {r : Record} (h : record ad recs now items = some r) {b : Entry.Post} (hb : .post b ∈ items) :
    u64 b.tweetId ∈ r.ids := by
  unfold record at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have shown : b.tweetId ∈ if b.ancestors = [] then [b.tweetId] else
        (b.ancestors ++ [b.tweetId]).foldr insertId [] := by
      split
      · simp
      · exact mem_foldr_insertId.2 (by simp)
    refine List.mem_flatMap.2 ⟨⟨.tweet, u64 b.tweetId :: if b.retweetedTweetId = 0 then [] else
      [u64 b.retweetedTweetId]⟩, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, hb, ?_⟩, rfl⟩,
      List.mem_cons_self⟩
    exact List.mem_map.2 ⟨b.tweetId, shown, rfl⟩

/-- **A known response is not repeated.** The history scan succeeded, the earlier
response's record is in it, and the conditions of `served_ids_known` hold. Then no
post of this response has an ID from that record. -/
theorem known_response_not_repeated {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} (hq : r.query = some p)
    (h : Entry.Serves env client (RequestFlow.Connected cfg st a) e r calls (.ok feed))
    (on : ∀ i, (cfg.settings i).servedHistory = true ∧
      (cfg.settings i).filters.enableServedFilterAllRequests = true)
    {now : Int} {minutes cap : Nat} {newer older : Hist} {old : Record} {module : Bool}
    (loaded : a.servedHistory = some
      ((recentIds now minutes cap (scan (newer ++ old :: older))).map UInt64.toNat, module))
    (hs : Newest (newer ++ old :: older)) (recent : now - minutes * 60000 ≤ old.time)
    (reach : newer.length < 100)
    (fits : (newer.flatMap Record.ids).length + old.ids.length ≤ cap) :
    ∀ y ∈ feed.items, ∀ b ∈ posts y.item, ∀ i ∈ old.ids, b.tweetId ≠ i.toNat := by
  obtain ⟨q, -, k⟩ := RequestFlow.never_returned hq h
  intro y hy b hb i hi same
  refine (k y hy b hb).2.2.2.2 (on _).2 ?_
  have : (outerQuery cfg a q).servedIds =
      (recentIds now minutes cap (scan (newer ++ old :: older))).map UInt64.toNat := by
    simp only [outerQuery, (on q.switchInputs).1, loaded]; rfl
  rw [this, same]
  exact List.mem_map_of_mem (served_ids_known hs recent reach fits i hi)

/-- The same, from one response to the next. A post that the earlier response `items` showed
is not in this one. -/
theorem shown_post_not_repeated {cfg : Config} {st : Stages} {a : Answers} {env : Entry.Env}
    {client : Entry.Client} {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls}
    {feed : Entry.Feed} {p : Entry.ProtoQuery} (hq : r.query = some p)
    (h : Entry.Serves env client (Connected cfg st a) e r calls (.ok feed))
    (on : ∀ i, (cfg.settings i).servedHistory = true ∧
      (cfg.settings i).filters.enableServedFilterAllRequests = true)
    {ad : String → UInt64} {recs : Bool} {items : List Entry.Item} {old : Record} {then_ : Int}
    (wrote : record ad recs then_ items = some old)
    {now : Int} {minutes cap : Nat} {newer older : Hist} {module : Bool}
    (loaded : a.servedHistory = some
      ((recentIds now minutes cap (scan (newer ++ old :: older))).map UInt64.toNat, module))
    (hs : Newest (newer ++ old :: older)) (recent : now - minutes * 60000 ≤ old.time)
    (reach : newer.length < 100)
    (fits : (newer.flatMap Record.ids).length + old.ids.length ≤ cap)
    {b : Entry.Post} (hb : .post b ∈ items) (small : b.tweetId < 2 ^ 64) :
    ∀ y ∈ feed.items, ∀ c ∈ posts y.item, c.tweetId ≠ b.tweetId := by
  intro y hy c hc same
  refine known_response_not_repeated hq h on loaded hs recent reach fits y hy c hc _
    (record_has_posts wrote hb) (same.trans ?_)
  exact (Nat.mod_eq_of_lt small).symm

/-! ## 9. Two requests, end to end -/

/-- VMRanker scores the candidates 1000, 999, 998 and so on. The other services say
nothing. -/
def steps : FilterComposition.Services where
  reply := fun name k _ xs => match k with
    | .score => if name = "VMRanker" then xs.zipIdx.map fun x => some (some (.fin (1000 - x.2))) else []
    | _ => []

/-- X's stages with those scores and a blender that passes its input on. -/
def flat : Stages := RequestFlow.published steps (fun _ xs => xs) fun _ _ => ⟨[], by simp⟩

/-- As `RequestFlow.serves_straight`, for `flat`. -/
theorem serves_flat {cfg : Config} {a : Answers} {env : Entry.Env} {client : Entry.Client}
    {e : Entry.Endpoint} {r : Entry.Request} {calls : Entry.Calls} {q0 : Entry.Query}
    (ha : Entry.Admits env e r calls.viewer calls.resurrection (.ok q0))
    (user : q0.userId ∉ Entry.testUsers) (trace : a.trace = none)
    (cards : Entry.headsShown (outerQuery cfg a q0) = false)
    (pre : (feedItems cfg flat a (outerQuery cfg a q0)).map (facts cfg) =
      survivors XFilters.forYouPre (feedQuery cfg (outerQuery cfg a q0))
        ((feedItems cfg flat a (outerQuery cfg a q0)).map (facts cfg)))
    (post : (feedItems cfg flat a (outerQuery cfg a q0)).map (facts cfg) =
      survivors XFilters.forYouPost (feedQuery cfg (outerQuery cfg a q0))
        ((feedItems cfg flat a (outerQuery cfg a q0)).map (facts cfg))) :
    ∃ feed, Entry.Serves env client (Connected cfg flat a) e r calls (.ok feed) ∧
      feed.items = (feedItems cfg flat a (outerQuery cfg a q0)).take feedSize := by
  let items := feedItems cfg flat a (outerQuery cfg a q0)
  let out : Entry.PipelineOutput := ⟨outerQuery cfg a q0, items.take feedSize, a.trace⟩
  have quiet : Entry.requestsTraceFrame client out = false := by
    rw [Entry.requestsTraceFrame, show out.trace = none from trace]; simp
  refine ⟨Entry.finish client out .failed fun i => Entry.settled Entry.cardBudgetMs (calls.card i),
    ⟨_, ha, _, ?_, rfl⟩, ?_⟩
  · rw [Entry.FeedFor, ite_eq_right user]
    exact ⟨out, ⟨rfl, rfl, items, items, ⟨pre, [], by simp [items]⟩, ⟨post, [], by simp [flat,
        RequestFlow.published]⟩, rfl⟩,
      _, _, fun k => absurd (quiet.symm.trans k) Bool.false_ne_true,
      fun i => Entry.settled_settles _ _, rfl⟩
  · have none1 : out.trace = none := trace
    simp only [Entry.finish, none1, Option.map_none, ite_self, Option.isSome_none, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [show Entry.headsShown out.query = false from cards]
    rfl

/-- Each number is larger than the one before. -/
def climbs : List Nat → Bool
  | a :: b :: ns => decide (a < b) && climbs (b :: ns)
  | _ => true

theorem climbs_pairwise : ∀ {ns : List Nat}, climbs ns = true → ns.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton ..
  | a :: b :: ns, h => by
    simp only [climbs, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := climbs_pairwise h.2
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 ih).1 x hx)

/-- IDs go up, and nothing is a repost. This is cheap to check. -/
def Rising (xs : List Cand) : Prop :=
  climbs (xs.map (·.id.toNat)) = true ∧ ∀ x ∈ xs, x.retweetOf = none

instance (xs : List Cand) : Decidable (Rising xs) := inferInstanceAs (Decidable (_ ∧ _))

theorem dedup_rising {key : Cand → UInt64} : ∀ (xs keep gone : List Cand),
    ((keep ++ xs).map (key · |>.toNat)).Pairwise (· < ·) →
    XFilters.dedupLoop key keep gone xs = (keep ++ xs, gone)
  | [], keep, gone, _ => by simp [XFilters.dedupLoop]
  | x :: xs, keep, gone, h => by
    have no : keep.any (XFilters.sameKey key x) = false := by
      rw [List.any_eq_false]
      intro k hk e
      rw [List.map_append] at h
      have := (List.pairwise_append.1 h).2.2 _ (List.mem_map_of_mem (f := fun c => (key c).toNat) hk)
        _ (List.mem_map_of_mem (f := fun c => (key c).toNat) List.mem_cons_self)
      rw [show key k = key x from by simpa [XFilters.sameKey] using e] at this
      exact Nat.lt_irrefl _ this
    rw [XFilters.dedupLoop, no]
    have := dedup_rising (key := key) xs (keep ++ [x]) gone (by simpa using h)
    simpa using this

theorem rising_id {xs : List Cand} (h : Rising xs) (q : XFilters.Query) :
    survivors [XFilters.dropDuplicatesFilter] q xs = xs := by
  have := dedup_rising (key := Cand.id) xs [] [] (climbs_pairwise h.1)
  show (XFilters.deduplicate Cand.id xs).1 = xs
  rw [XFilters.deduplicate, this]; rfl

theorem rising_original {xs : List Cand} (h : Rising xs) (q : XFilters.Query) :
    survivors [XFilters.retweetDeduplicationFilter] q xs = xs := by
  have e : xs.map (fun c => c.original.toNat) = xs.map (·.id.toNat) :=
    List.map_congr_left fun c hc => by rw [XFilters.Cand.original, h.2 c hc, Option.getD_none]
  have := dedup_rising (key := Cand.original) xs [] [] (by
    rw [List.nil_append, e]; exact climbs_pairwise h.1)
  show (XFilters.deduplicate Cand.original xs).1 = xs
  rw [XFilters.deduplicate, this]; rfl

/-- The filters before scoring, for a list without repeats. -/
theorem pre_of {q : XFilters.Query} {xs ys zs : List Cand} (r1 : Rising xs)
    (h1 : survivors ((phoenixPre.drop 1).take 8) q xs = ys) (r2 : Rising ys)
    (h2 : survivors (phoenixPre.drop 10) q ys = zs) : survivors phoenixPre q xs = zs := by
  have e : phoenixPre = [XFilters.dropDuplicatesFilter] ++ ((phoenixPre.drop 1).take 8 ++
    ([XFilters.retweetDeduplicationFilter] ++ phoenixPre.drop 10)) := rfl
  rw [e, XFilters.survivors_append, rising_id r1, XFilters.survivors_append, h1,
    XFilters.survivors_append, rising_original r2, h2]

theorem all_kept {q : XFilters.Query} : ∀ (fs : List XFilters.PostFilter),
    (∀ f ∈ fs, ∀ ys, (f.run q ys).1.Sublist ys) → ∀ xs, (survivors fs q xs).Sublist xs
  | [], _, _ => .refl _
  | f :: fs, h, xs => by
    rw [XFilters.survivors_cons]
    refine (all_kept fs (fun g hg => h g (List.mem_cons_of_mem _ hg)) _).trans ?_
    split
    · exact h f List.mem_cons_self xs
    · exact .refl _

/-- Outside the two deduplicators, a filter only drops posts. -/
theorem pre_drops (q : XFilters.Query) : ∀ f ∈ (phoenixPre.drop 1).take 8 ++ phoenixPre.drop 10,
    ∀ ys, (f.run q ys).1.Sublist ys := by
  intro f hf ys
  simp only [phoenixPre, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    exact XFilters.walk_sublist _ _
  all_goals first
    | exact List.filter_sublist
    | (simp only [XFilters.topicIdsFilter, XFilters.partition]
       split <;> split <;> first
        | exact .refl _
        | exact List.filter_sublist
        | exact List.filter_sublist.trans List.filter_sublist)

/-- If the lengths agree, the filters kept everything. Lengths are cheap to compare. -/
theorem pre_id {q : XFilters.Query} {xs : List Cand} (r : Rising xs)
    (h1 : (survivors ((phoenixPre.drop 1).take 8) q xs).length = xs.length)
    (h2 : (survivors (phoenixPre.drop 10) q xs).length = xs.length) : survivors phoenixPre q xs = xs :=
  pre_of r ((all_kept _ (fun f hf => pre_drops q f (List.mem_append_left _ hf)) _).eq_of_length h1) r
    ((all_kept _ (fun f hf => pre_drops q f (List.mem_append_right _ hf)) _).eq_of_length h2)

theorem inner_of {c : Config} {a : Answers} {q : Entry.Query} {i : XFilters.Query}
    {xs zs ps : List Cand} (hi : innerQuery c a q = i) (h0 : hydrated c a q = xs)
    (h1 : survivors phoenixPre i xs = zs)
    (h2 : (survivors phoenixPost i (flat.mid i zs)).take XFilters.resultSize = ps) :
    innerPosts c flat a q = ps := by
  have e : innerPosts c flat a q = XFilters.execute phoenixPre phoenixPost XFilters.resultSize
    (flat.mid (innerQuery c a q)) (innerQuery c a q) (hydrated c a q) := rfl
  rw [e, hi, h0, XFilters.execute, h1, h2]

/-- 50 original posts by each account in `who`, in that order. Smaller IDs are newer. -/
def thunderPosts (who : List Nat) : List Retrieval.Thunder.Post := who.flatMap fun u =>
  (List.range 50).map fun n => { id := 1000 * u + n, author := u, created := 12000 - (1000 * u + n : Nat) }

/-- The candidates that ThunderSource makes of them. -/
def fifty (who : List Nat) : List Cand := (thunderPosts who).map (RequestFlow.fromThunder .inNetwork)

/-- A store with 50 posts by every account from 1 to 11. -/
def shelf : Retrieval.Thunder.Store where
  posts i := if 1000 ≤ i ∧ i < 12000 ∧ i % 1000 < 50 then
    some { id := i, author := i / 1000, created := 12000 - (i : Nat) } else none
  originals u := (List.range 50).reverse.map fun n => ⟨1000 * u + n, 12000 - (1000 * u + n : Nat)⟩

theorem shelf_consistent : Retrieval.Thunder.Consistent
    ⟨fun i => i / 1000, fun i => 12000 - (i : Nat), fun _ => true⟩ shelf := by
  constructor
  · intro i p h
    unfold shelf at h
    dsimp only at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  · intro u _ t ht
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ht
    have := List.mem_range.1 (List.mem_reverse.1 hn)
    refine ⟨?_, rfl, rfl⟩
    show (1000 * u + n) / 1000 = u
    omega
  · intro u _ t ht; cases ht
  · intro u _ t ht; cases ht

/-- A 48-hour window at the published limits: 50 originals and 30 replies per author, and
1,200 posts. -/
theorem shelf_answers {i : RequestFlow.FQuery} (who : List Nat)
    (h : Retrieval.Thunder.allPosts shelf ⟨20000, 172800, 9, []⟩ 500 50 30
      (Retrieval.Thunder.requestUsers 10000 InNetwork.blocked (i.followed.map (·.toUInt64.toNat))) 10000 10000
        = thunderPosts who)
    (up : climbs ((thunderPosts who).map (·.id)) = true) (few : (thunderPosts who).length ≤ 1200) :
    RequestFlow.ThunderReply i (fifty who) := by
  refine ⟨_, shelf, ⟨20000, 172800, 9, []⟩, 500, 50, 30, 10000, 1200, InNetwork.blocked, 10000, 10000,
    thunderPosts who, .inNetwork, shelf_consistent, (fun _ h => by cases h), ?_, rfl⟩
  refine ⟨thunderPosts who, by rw [h], ?_, (List.take_of_length_le few).symm⟩
  have made : ∀ p ∈ thunderPosts who, p.created = 12000 - (p.id : Nat) := by
    intro p hp
    obtain ⟨u, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
    rfl
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.1 (climbs_pairwise up))
  intro a b ha hb lt
  rw [made a ha, made b hb]; omega

/-- The same posts, marked in-network and scored by position. -/
def marked (who : List Nat) (score : Nat → Option F64) : List Cand := (fifty who).zipIdx.map fun x =>
  { x.1 with inNetwork := some true, score := score x.2 }

def unscored : Nat → Option F64 := fun _ => none
def down : Nat → Option F64 := fun n => some (.fin (1000 - n))
def ten : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11]
def nine : List Nat := [2, 3, 4, 5, 6, 7, 8, 10, 11]

/-- The first request. Viewer 9 follows ten accounts, and the profile turns
recommendations off. The cache is empty and Thunder answers in full. -/
def before : Answers :=
  { world with
    followed := some [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], cached := some []
    source := fun
      | .thunder, _ => .ok (fifty ten)
      | _, _ => .ok [] }

/-- The query of both requests. -/
def same : Entry.Query := queryOf ask (.ok profile)

def writer : Writer Cand := { weight := Cand.score }

/-- What the first request asks Redis to store. -/
def written : List Cand := payload cfg writer steps before same

/-- The history record of a response at 0 ms. -/
def recorded (items : List Entry.FeedItem) : Hist :=
  (record (fun _ => 0) false 0 (items.map (·.item))).toList

/-- The second request, one minute later. The viewer has unfollowed account 1, and
Thunder answers for the nine accounts left. `cache` and `history` are what is stored. -/
def after (cache : List Cand) (history : Hist) : Answers :=
  { before with
    followed := some [2, 3, 4, 5, 6, 7, 8, 10, 11], cached := some cache
    servedHistory := some ((recentIds 60000 10 100 (scan history)).map UInt64.toNat, true)
    source := fun
      | .thunder, _ => .ok (fifty nine)
      | _, _ => .ok [] }

/-- Post `n` of account `u`, marked in-network. -/
def post (u n : Nat) : Entry.FeedItem :=
  { item := .post { tweetId := 1000 * u + n, authorId := u, inNetwork := true, brandSafetyVerdict := 3 } }

/-- Both answers are ones that the Thunder model can give for the viewer's follow list. -/
theorem thunder_can_answer : (∀ i : RequestFlow.FQuery, i.followed = before.followed.getD [] →
      RequestFlow.ThunderReply i (fifty ten)) ∧
    ∀ i : RequestFlow.FQuery, i.followed = (after [] []).followed.getD [] →
      RequestFlow.ThunderReply i (fifty nine) :=
  ⟨fun i hi => shelf_answers ten (by rw [hi]; decide +kernel) (by decide +kernel) (by decide +kernel),
    fun i hi => shelf_answers nine (by rw [hi]; decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Viewer 9's request gets this response. -/
def Gets (a : Answers) (items : List Entry.FeedItem) : Prop :=
  ∃ feed, Entry.Serves env client (Connected cfg flat a) .forYou { query := some ask }
    (calls answers) (.ok feed) ∧ feed.items = items

theorem gets_of {a : Answers} {ps : List Cand} {items : List Entry.FeedItem}
    (h : innerPosts cfg flat a (outerQuery cfg a same) = ps)
    (e : Entry.sourceItems (outerQuery cfg a same) cfg.label
      (ps.map (wire a (innerQuery cfg a (outerQuery cfg a same)))) (some []) = items)
    (trace : a.trace = none) (cards : Entry.headsShown (outerQuery cfg a same) = false)
    (extra : ∀ s, a.extra s = .ok [])
    (off : XFilters.carouselEnabled (innerQuery cfg a (outerQuery cfg a same)) = false)
    (pre : items.map (facts cfg) = survivors XFilters.forYouPre (feedQuery cfg (outerQuery cfg a same))
      (items.map (facts cfg)))
    (post : items.map (facts cfg) = survivors XFilters.forYouPost (feedQuery cfg (outerQuery cfg a same))
      (items.map (facts cfg)))
    (short : items.length ≤ feedSize) : Gets a items := by
  have ha : Entry.Admits env .forYou { query := some ask } (calls answers).viewer
      (calls answers).resurrection (.ok same) := ⟨.ok profile, .ok none, .inl rfl, .inl rfl, rfl⟩
  have c : RequestFlow.carousel cfg flat a (outerQuery cfg a same) = [] := by
    simp [RequestFlow.carousel, off]
  have on : (cfg.settings (outerQuery cfg a same).switchInputs).adsOnly = false := rfl
  have push : (outerQuery cfg a same).pushToHomePostId = none := rfl
  have f : feedItems cfg flat a (outerQuery cfg a same) = items := by
    simp [feedItems, Retrieval.Pipeline.fetch, RequestFlow.feedSources, RequestFlow.feedSourceOn,
      RequestFlow.feedAnswer, RequestFlow.scoredItems, on, push, extra, c, h, e, Except.map]
  obtain ⟨feed, h, k⟩ := serves_flat (cfg := cfg) (a := a) (client := client) ha (by decide) trace
    cards (by rw [f]; exact pre) (by rw [f]; exact post)
  exact ⟨feed, h, by rw [k, f, List.take_of_length_le short]⟩

/-- The viewer's follow list over time. Account 1 leaves it after one second. -/
def followed (t : Nat) : List Int64 :=
  if t < 1000 then [1, 2, 3, 4, 5, 6, 7, 8, 10, 11] else [2, 3, 4, 5, 6, 7, 8, 10, 11]

/-- 500 posts are enough. Nothing here is carousel-only. -/
def enough (ps : List Cand) : Bool := decide (RequestFlow.cacheThreshold ≤ ps.length)

/-- What requests of viewer 9 may write. The key is the viewer's ID. -/
abbrev Writes : Nat → Nat → List Cand → Prop := Fills (·.userId) followed cfg writer steps 9

theorem writes_it : Writes 0 9 written :=
  ⟨before, same, rfl, rfl, by decide +kernel, by decide +kernel, .inl rfl, rfl⟩

/-- The first request's write lands after 40 ms, and a minute passes. -/
theorem write_lands : ∃ S, Reach enough Writes S ∧ S.now = 60000 ∧
    get S.log 9 S.now = some ⟨9, 0, written⟩ :=
  ⟨⟨60000, [(40, ⟨9, 0, written⟩)], []⟩,
    ((((Reach.start).step (.miss _ writes_it)).step (.wait _ 40)).step (.commit _ [] [] _ rfl)).step
      (.wait _ 59960), rfl, rfl⟩

/-- The write is lost. -/
theorem write_lost : ∃ S, Reach enough Writes S ∧ S.now = 60000 ∧ get S.log 9 S.now = none :=
  ⟨⟨60000, [], []⟩,
    (((Reach.start).step (.miss _ writes_it)).step (.lose _ [] [] _ rfl)).step (.wait _ 60000), rfl, rfl⟩

theorem before_hydrated : hydrated cfg before same = marked ten unscored := by decide +kernel

theorem before_pre : survivors phoenixPre (innerQuery cfg before same) (marked ten unscored) =
    marked ten unscored := pre_id (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem before_scored : scored cfg steps before same = marked ten down := by
  unfold scored
  rw [before_hydrated, before_pre]
  decide +kernel

theorem written_eq : written = marked ten down := by
  unfold written payload handed finalists
  rw [before_scored]
  decide +kernel

/-- The first response has 35 posts by account 1. The request stores 500 posts, 50 for
each of ten authors, and the record holds the 35 IDs. -/
theorem first_request : Gets before ((List.range 35).map (post 1)) ∧ written.length = 500 ∧
    written.map Cand.author = (ten.flatMap fun u => List.replicate 50 (u64 u)) ∧
    recorded ((List.range 35).map (post 1)) =
      [⟨0, (List.range 35).map fun n => ⟨.tweet, [u64 (1000 + n)]⟩⟩] := by
  refine ⟨gets_of (ps := (marked ten down).take 35) (inner_of rfl before_hydrated before_pre
    (by decide +kernel)) (by decide +kernel)
    rfl rfl (fun _ => rfl) rfl (by decide +kernel) (by decide +kernel) (by decide), ?_, ?_, ?_⟩
  · rw [written_eq]; decide +kernel
  · rw [written_eq]; decide +kernel
  · decide +kernel

theorem second_cache_only : Gets (after written []) ((List.range 35).map (post 1)) := by
  rw [written_eq]
  exact gets_of (ps := (marked ten down).take 35) (inner_of (xs := marked ten down) rfl
    (by decide +kernel) (pre_id (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    rfl rfl (fun _ => rfl) rfl (by decide +kernel) (by decide +kernel) (by decide)

theorem second_both : Gets (after written (recorded ((List.range 35).map (post 1))))
    ((List.range' 35 15).map (post 1) ++ (List.range 20).map (post 2)) := by
  rw [written_eq, first_request.2.2.2]
  exact gets_of (ps := (((marked ten down).drop 35).take 35).zipIdx.map fun x =>
      { x.1 with score := down x.2 }) (inner_of (xs := marked ten down)
    (zs := (marked ten down).drop 35) rfl (by decide +kernel) (pre_of (ys := marked ten down) (by decide +kernel)
      ((all_kept _ (fun f hf => pre_drops _ f (List.mem_append_left _ hf)) _).eq_of_length (by decide +kernel))
      (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    rfl rfl (fun _ => rfl) rfl (by decide +kernel) (by decide +kernel) (by decide)

theorem second_no_cache : Gets (after [] (recorded ((List.range 35).map (post 1))))
    ((List.range 35).map (post 2)) := by
  rw [first_request.2.2.2]
  exact gets_of (ps := (marked nine down).take 35) (inner_of (xs := marked nine unscored) rfl
    (by decide +kernel) (pre_id (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    rfl rfl (fun _ => rfl) rfl (by decide +kernel) (by decide +kernel) (by decide)

/-- What the second request finds in the cache. -/
def found (S : State Nat Cand) : List Cand := (get S.log 9 S.now).elim [] (·.posts)

/-- **The stale result is reachable.** The viewer follows ten accounts and unfollows
account 1 after the first response, which showed 35 of its posts. A minute later the
response depends on which of the first request's two independent writes landed.
- Cache only: the same 35 posts by account 1 again, all marked in-network.
- Cache and history: 15 more posts by account 1, still marked in-network, and 20 by
  account 2.
- History only: nothing by account 1. -/
theorem stale_result_reachable :
    Gets before ((List.range 35).map (post 1)) ∧
    (∃ S, Reach enough Writes S ∧ S.now = 60000 ∧
      Gets (after (found S) []) ((List.range 35).map (post 1)) ∧
      Gets (after (found S) (recorded ((List.range 35).map (post 1))))
        ((List.range' 35 15).map (post 1) ++ (List.range 20).map (post 2))) ∧
    (∃ S, Reach enough Writes S ∧ S.now = 60000 ∧
      Gets (after (found S) (recorded ((List.range 35).map (post 1)))) ((List.range 35).map (post 2))) ∧
    ∀ c h, u64 1 ∉ followedIds (after c h) := by
  refine ⟨first_request.1, ?_, ?_, fun c h => ?_⟩
  · obtain ⟨S, h1, h2, h3⟩ := write_lands
    have e : found S = written := by unfold found; rw [h3, Option.elim_some]
    exact ⟨S, h1, h2, by rw [e]; exact second_cache_only, by rw [e]; exact second_both⟩
  · obtain ⟨S, h1, h2, h3⟩ := write_lost
    have e : found S = [] := by unfold found; rw [h3, Option.elim_none]
    exact ⟨S, h1, h2, by rw [e]; exact second_no_cache⟩
  · show u64 1 ∉ [(2 : Int64), 3, 4, 5, 6, 7, 8, 10, 11].map Int64.toUInt64
    decide

/-! ## 10. All writes succeed and a post still returns -/

/-- 35 replies, 18 by account 2 and 17 by account 3, each under two older posts of its own
conversation. `history` is what is stored. -/
def replies (history : Hist) : Answers :=
  { before with
    servedHistory := some ((recentIds 60000 10 100 (scan history)).map UInt64.toNat, true)
    source := fun
      | .thunder, _ => .ok ((List.range 35).map fun n =>
          { id := u64 (7000 + n), author := if n < 18 then 2 else 3, replyTo := some (u64 (5000 + n))
            ancestors := [u64 (5000 + n), u64 (3000 + n)] })
      | _, _ => .ok [] }

def threaded (n : Nat) : Entry.FeedItem :=
  { item := .post { tweetId := 7000 + n, authorId := if n < 18 then 2 else 3, inNetwork := true
                    brandSafetyVerdict := 3, inReplyToTweetId := 5000 + n
                    ancestors := [5000 + n, 3000 + n] } }

theorem replies_answer (h : Hist) {ps : List Cand} {items : List Entry.FeedItem}
    (e1 : innerPosts cfg flat (replies h) (outerQuery cfg (replies h) same) = ps)
    (e2 : Entry.sourceItems (outerQuery cfg (replies h) same) cfg.label (ps.map (wire (replies h)
      (innerQuery cfg (replies h) (outerQuery cfg (replies h) same)))) (some []) = items)
    (pre : items.map (facts cfg) = survivors XFilters.forYouPre
      (feedQuery cfg (outerQuery cfg (replies h) same)) (items.map (facts cfg)))
    (post : items.map (facts cfg) = survivors XFilters.forYouPost
      (feedQuery cfg (outerQuery cfg (replies h) same)) (items.map (facts cfg)))
    (short : items.length ≤ feedSize) : Gets (replies h) items :=
  gets_of e1 e2 rfl rfl (fun _ => rfl) rfl pre post short

/-- **Every write succeeds, and two posts return.** The first response writes 105 IDs, since
each reply also lists its two ancestors. The next request keeps 100 of them, so it does
not know the last two posts. -/
theorem cap_repeats_posts : Gets (replies []) ((List.range 35).map threaded) ∧
    (recorded ((List.range 35).map threaded)).map (·.ids.length) = [105] ∧
    Gets (replies (recorded ((List.range 35).map threaded))) [threaded 33, threaded 34] :=
  ⟨replies_answer _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel,
    replies_answer _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end ForYou.SideEffects
