import Retrieval

/-!
Thunder, the in-network post store and service, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

Retrieval.lean models single inserts, deletes and reads. This module adds trimming, startup, the
video path, request limits, Kafka intake and interleaved access, and proves when the store is exact.

These are theorems about definitions written by hand from the Rust. checks/Thunder.py runs the
upstream files against them. notes/Thunder.md lists findings, assumptions and gaps.
-/
namespace ForYou.InNetwork
open ForYou.Retrieval ForYou.Retrieval.Thunder

/-! ## Timelines -/

theorem put_same {β : Type} (f : Nat → β) (k : Nat) (v : β) : put f k v k = v := by simp [put]

theorem put_other {β : Type} (f : Nat → β) {k i : Nat} (v : β) (h : i ≠ k) :
    put f k v i = f i := by simp [put, h]

def tiny (p : Post) : Tiny := ⟨p.id, p.created⟩

/-- The three per-author maps. -/
inductive Line where
  | originals | secondary | videos
deriving DecidableEq, Repr

def line (s : Store) : Line → Nat → List Tiny
  | .originals => s.originals
  | .secondary => s.secondary
  | .videos => s.videos

/-- What every post on a line satisfies. -/
def Line.holds : Line → Post → Bool
  | .originals, p => isOriginal p
  | .secondary, p => !isOriginal p
  | .videos, p => !p.isReply

/-- Which lines `insert_posts_internal` pushes `p` to, given the payloads at that moment. -/
def Line.takes (posts : Nat → Option Post) (p : Post) : Line → Bool
  | .originals => isOriginal p
  | .secondary => !isOriginal p
  | .videos => videoEligible posts p

theorem takes_holds {posts : Nat → Option Post} {p : Post} {L : Line} (h : L.takes posts p) :
    L.holds p := by
  cases L with
  | originals => exact h
  | secondary => exact h
  | videos =>
    simp only [Line.takes, videoEligible, Bool.and_eq_true] at h
    exact h.1

/-- One insertion of an unknown, undeleted post, map by map. -/
theorem insertOne_new {cap : Nat} {s : Store} {p : Post} (hd : s.deleted p.id = false)
    (hn : s.posts p.id = none) : ∃ ev : List Nat,
    (insertOne cap s p).deleted = s.deleted ∧ (insertOne cap s p).ready = s.ready ∧
    (∀ i, (insertOne cap s p).posts i =
      if i ∈ ev then none else put s.posts p.id (some p) i) ∧
    (∀ L u, line (insertOne cap s p) L u =
      if u = p.author ∧ L.takes (put s.posts p.id (some p)) p then
        (push cap s.ready (line s L u) (tiny p)).1 else line s L u) ∧
    (∀ i, i ∈ ev ↔ ∃ L, L.takes (put s.posts p.id (some p)) p ∧
      i ∈ (push cap s.ready (line s L p.author) (tiny p)).2) := by
  let posts := put s.posts p.id (some p)
  refine ⟨(push cap s.ready ((if isOriginal p then s.originals else s.secondary) p.author)
    (tiny p)).2 ++ (if videoEligible posts p then push cap s.ready (s.videos p.author) (tiny p)
      else (s.videos p.author, [])).2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [insertOne, hd, hn]
  · simp [insertOne, hd, hn]
  · intro i; simp [insertOne, hd, hn, tiny, posts]
  · intro L u
    by_cases hu : u = p.author
    · subst hu
      cases L
      · by_cases ho : isOriginal p <;>
          simp [insertOne, hd, hn, line, Line.takes, tiny, ho, put_same]
      · by_cases ho : isOriginal p <;>
          simp [insertOne, hd, hn, line, Line.takes, tiny, ho, put_same]
      · by_cases hv : videoEligible (put s.posts p.id (some p)) p <;>
          simp [insertOne, hd, hn, line, Line.takes, tiny, hv, put_same]
    · cases L <;> by_cases ho : isOriginal p <;>
        simp [insertOne, hd, hn, line, ho, put_other, hu]
  · intro i
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · by_cases ho : isOriginal p
        · exact ⟨.originals, ho, by simpa [ho, line] using h⟩
        · exact ⟨.secondary, by simp [Line.takes, ho], by simpa [ho, line] using h⟩
      · split at h
        · rename_i hv; exact ⟨.videos, hv, h⟩
        · simp at h
    · rintro ⟨L, ht, h⟩
      cases L with
      | originals => left; simpa [show isOriginal p = true from ht, line] using h
      | secondary =>
        left
        have : isOriginal p = false := by simpa [Line.takes] using ht
        simpa [this, line] using h
      | videos => right; rw [ite_eq_left (show videoEligible posts p = true from ht)]; exact h

/-- Below the cap nothing is evicted, and the only new entry is the post itself. -/
theorem push_room {cap : Nat} {ready : Bool} {tl : List Tiny} (h : tl.length < cap) (t : Tiny) :
    (push cap ready tl t).2 = [] ∧
    (push cap ready tl t).1 = if ready then insertByTime tl t else tl ++ [t] := by
  have h0 : tl.length + 1 - cap = 0 := by omega
  have h1 : ¬cap ≤ tl.length := by omega
  unfold push
  cases ready <;> simp [h0, h1]

theorem push_room_perm {cap : Nat} {ready : Bool} {tl : List Tiny} (h : tl.length < cap)
    (t : Tiny) : (push cap ready tl t).1.Perm (t :: tl) := by
  rw [(push_room h t).2]
  split
  · exact insertByTime_perm tl t
  · exact List.perm_append_singleton t tl

theorem push_evicts_mem {cap : Nat} {ready : Bool} {tl : List Tiny} {t : Tiny} {i : Nat}
    (h : i ∈ (push cap ready tl t).2) : i = t.id ∨ i ∈ tl.map Tiny.id := by
  have := (push_perm cap ready tl t).mem_iff.1 (List.mem_append_right _ h)
  simpa using this

theorem push_sorted {cap : Nat} {tl : List Tiny} (h : Sorted tl) (t : Tiny) :
    Sorted (push cap true tl t).1 := by
  unfold push
  simp only [ite_true]
  split
  · exact h
  · exact insertByTime_sorted (h.sublist (List.drop_sublist ..)) t

/-! ## Trimming (`trim_old_posts`, post_store.rs:552-674) -/

/-- The clock test used by the trimmer. -/
def expired (now ret : Int) (t : Tiny) : Bool := decide (ret < now - t.created)

/-- IDs removed from one timeline. -/
def popped (cap : Nat) (now ret : Int) (tl : List Tiny) : List Nat :=
  (tl.take (tl.length - (trim cap now ret tl).length)).map Tiny.id

theorem popped_append (cap : Nat) (now ret : Int) (tl : List Tiny) :
    popped cap now ret tl ++ (trim cap now ret tl).map Tiny.id = tl.map Tiny.id := by
  unfold popped
  rw [← List.map_append]
  exact congrArg _ (List.suffix_iff_eq_append.1 (trim_suffix cap now ret tl))

/-- `trim_map` on one of the three maps. Key 0 is the deletion log: its expired prefix also clears
tombstones. Other keys are visited when `user_id % 5 = trim_iter % 5`. `us` are the map's keys. -/
def sweepMap (cap : Nat) (now ret : Int) (k : Nat) (us : List Nat)
    (x : (Nat → List Tiny) × (Nat → Option Post) × (Nat → Bool)) :
    (Nat → List Tiny) × (Nat → Option Post) × (Nat → Bool) :=
  let (m, posts, deleted) := x
  let log := ((m 0).takeWhile (expired now ret)).map Tiny.id
  let gone := log ++
    (us.filter fun u => u != 0 && u % 5 == k % 5).flatMap fun u => popped cap now ret (m u)
  (fun u => if u = 0 then (m 0).dropWhile (expired now ret)
      else if u % 5 = k % 5 then trim cap now ret (m u) else m u,
   fun i => if gone.contains i then none else posts i,
   fun i => if log.contains i then false else deleted i)

/-- Originals, then secondary, then videos, sharing payloads and tombstones. The clock is read
once. `us` stands for the keys of all three maps. -/
def trimStore (cap : Nat) (now ret : Int) (k : Nat) (us : List Nat) (s : Store) : Store :=
  let a := sweepMap cap now ret k us (s.originals, s.posts, s.deleted)
  let b := sweepMap cap now ret k us (s.secondary, a.2.1, a.2.2)
  let c := sweepMap cap now ret k us (s.videos, b.2.1, b.2.2)
  { s with originals := a.1, secondary := b.1, videos := c.1, posts := c.2.1, deleted := c.2.2 }

/-- Every author with a timeline is among the visited keys. -/
def Covers (us : List Nat) (s : Store) : Prop := ∀ L u, line s L u ≠ [] → u ∈ us

/-- The net effect of a trim when only the originals map uses key 0. -/
theorem trimStore_spec {cap : Nat} {now ret : Int} {k : Nat} {us : List Nat} {s : Store}
    (hc : Covers us s) (h2 : s.secondary 0 = []) (h3 : s.videos 0 = []) : ∃ gone : List Nat,
    (trimStore cap now ret k us s).ready = s.ready ∧
    (∀ L u, u ≠ 0 → line (trimStore cap now ret k us s) L u =
      if u % 5 = k % 5 then trim cap now ret (line s L u) else line s L u) ∧
    (trimStore cap now ret k us s).originals 0 = (s.originals 0).dropWhile (expired now ret) ∧
    (trimStore cap now ret k us s).secondary 0 = [] ∧
    (trimStore cap now ret k us s).videos 0 = [] ∧
    (∀ i, (trimStore cap now ret k us s).posts i = if i ∈ gone then none else s.posts i) ∧
    (∀ i, (trimStore cap now ret k us s).deleted i =
      if i ∈ ((s.originals 0).takeWhile (expired now ret)).map Tiny.id then false
      else s.deleted i) ∧
    (∀ i, i ∈ gone ↔ i ∈ ((s.originals 0).takeWhile (expired now ret)).map Tiny.id ∨
      ∃ L u, u ≠ 0 ∧ u % 5 = k % 5 ∧ i ∈ popped cap now ret (line s L u)) := by
  let part (m : Nat → List Tiny) := (us.filter fun u => u != 0 && u % 5 == k % 5).flatMap
    fun u => popped cap now ret (m u)
  refine ⟨((s.originals 0).takeWhile (expired now ret)).map Tiny.id ++ part s.originals ++
    part s.secondary ++ part s.videos, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L u hu; cases L <;> simp [trimStore, sweepMap, line, hu]
  · simp [trimStore, sweepMap]
  · simp [trimStore, sweepMap, h2]
  · simp [trimStore, sweepMap, h3]
  · intro i
    simp only [trimStore, sweepMap, h2, h3, List.takeWhile_nil, List.map_nil, List.nil_append,
      List.contains_iff_mem, List.mem_append, part]
    by_cases a : i ∈ ((s.originals 0).takeWhile (expired now ret)).map Tiny.id <;>
    by_cases b : i ∈ part s.originals <;> by_cases c : i ∈ part s.secondary <;>
    by_cases d : i ∈ part s.videos <;> simp only [part] at b c d <;> simp [a, b, c, d]
  · intro i
    simp [trimStore, sweepMap, h2, h3]
  · intro i
    have key : ∀ L : Line, i ∈ part (line s L) ↔
        ∃ u, u ≠ 0 ∧ u % 5 = k % 5 ∧ i ∈ popped cap now ret (line s L u) := by
      intro L
      simp only [part, List.mem_flatMap, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq]
      constructor
      · rintro ⟨u, ⟨-, a, b⟩, c⟩; exact ⟨u, a, b, c⟩
      · rintro ⟨u, a, b, c⟩
        refine ⟨u, ⟨hc L u fun e => ?_, a, b⟩, c⟩
        rw [e] at c; simp [popped, trim] at c
    have k1 := key .originals
    have k2 := key .secondary
    have k3 := key .videos
    simp only [line] at k1 k2 k3
    simp only [List.mem_append, k1, k2, k3]
    constructor
    · rintro (((h | ⟨u, h⟩) | ⟨u, h⟩) | ⟨u, h⟩)
      · exact .inl h
      · exact .inr ⟨.originals, u, h⟩
      · exact .inr ⟨.secondary, u, h⟩
      · exact .inr ⟨.videos, u, h⟩
    · rintro (h | ⟨L, u, h⟩)
      · exact .inl (.inl (.inl h))
      · cases L
        · exact .inl (.inl (.inr ⟨u, h⟩))
        · exact .inl (.inr ⟨u, h⟩)
        · exact .inr ⟨u, h⟩

/-- Below the cap, trimming pops only expired entries, sorted or not. -/
theorem popped_expired {cap : Nat} {now ret : Int} {tl : List Tiny} (h : tl.length ≤ cap)
    {i : Nat} (hi : i ∈ popped cap now ret tl) : ∃ t ∈ tl, t.id = i ∧ t.created < now - ret := by
  induction tl with
  | nil => simp [popped, trim] at hi
  | cons t ts ih =>
    have hl : ¬cap < (t :: ts).length := by omega
    by_cases he : ret < now - t.created
    · have e : trim cap now ret (t :: ts) = trim cap now ret ts := by
        rw [trim]; simp [he]
      have hle := (trim_suffix cap now ret ts).length_le
      have : popped cap now ret (t :: ts) = t.id :: popped cap now ret ts := by
        unfold popped
        rw [e, List.length_cons, show ts.length + 1 - (trim cap now ret ts).length =
          (ts.length - (trim cap now ret ts).length) + 1 by omega]
        simp
      rw [this] at hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨t, by simp, rfl, by omega⟩
      · obtain ⟨x, hx, h1, h2⟩ := ih (by simp at h; omega) hi
        exact ⟨x, by simp [hx], h1, h2⟩
    · have e : trim cap now ret (t :: ts) = t :: ts := by
        rw [trim, ite_eq_right (by simp only [not_or]; exact ⟨hl, he⟩)]
      simp [popped, e] at hi

/-- Trim iterations 1, 2, 3, ... reach every author within five ticks. -/
theorem trim_round (n u : Nat) : ∃ j, j < 5 ∧ (n + j) % 5 = u % 5 :=
  ⟨(u % 5 + 5 - n % 5) % 5, by omega, by omega⟩

/-! ## Histories -/

/-- External contract. A post ID always arrives with the same payload, so redelivery repeats a
message. `gap` bounds the time between two trims of one author (nominally 5 ticks of 2 minutes),
including startup. -/
structure Env where
  post : Nat → Post
  cap : Nat
  ret : Int
  gap : Int
  start : Int

/-- The store with ghost history: the latest clock reading, the last trim time of each residue
class, the posts that passed the time gate and the IDs ever deleted. -/
structure World where
  store : Store
  clock : Int
  swept : Nat → Int
  offered : List Post
  dead : List Nat

def resweep (swept : Nat → Int) (k : Nat) (now : Int) : Nat → Int :=
  fun j => if j = k % 5 then now else swept j

/-- `sort_all_user_posts` and the `initialized` flag. Any order of equal times is allowed. -/
def SortOf (s s' : Store) : Prop :=
  s'.posts = s.posts ∧ s'.deleted = s.deleted ∧ s'.ready = true ∧
  ∀ L u, (line s' L u).Perm (line s L u) ∧ Sorted (line s' L u)

/-- `insert_posts` for one post (post_store.rs:176-196). -/
def World.insert (E : Env) (now : Int) (p : Post) (w : World) : World :=
  if admissible now E.ret p then
    ⟨insertOne E.cap w.store p, now, w.swept, p :: w.offered, w.dead⟩
  else { w with clock := now }

/-- Every state reached from an empty store by inserts in any order with any repeats, deletes
before or after the post, one startup or more, and trims. Each constructor is one atomic step. -/
inductive Reach (E : Env) : World → Prop where
  | boot : Reach E ⟨{ ready := false }, E.start, fun _ => E.start, [], []⟩
  | insert {w : World} (h : Reach E w) (now : Int) (p : Post) (ht : w.clock ≤ now)
      (hp : E.post p.id = p) (ha : p.author ≠ 0) (hg : now - w.swept (p.author % 5) ≤ E.gap) :
      Reach E (w.insert E now p)
  | delete {w : World} (h : Reach E w) (i : Nat) (t : Int) (ht : (E.post i).created ≤ t) :
      Reach E { w with store := markDeleted w.store i t, dead := i :: w.dead }
  | start {w : World} (h : Reach E w) (s : Store) (hs : SortOf w.store s) :
      Reach E { w with store := s }
  | trim {w : World} (h : Reach E w) (now : Int) (k : Nat) (us : List Nat) (ht : w.clock ≤ now)
      (hr : w.store.ready) (hc : Covers us w.store) :
      Reach E { w with store := trimStore E.cap now E.ret k us w.store, clock := now, swept := resweep w.swept k now }

theorem insertOne_posts {cap : Nat} {s : Store} {p q : Post} {i : Nat}
    (h : (insertOne cap s p).posts i = some q) :
    (i = p.id ∧ q = p ∧ s.deleted p.id = false) ∨ s.posts i = some q := by
  by_cases hd : s.deleted p.id
  · right; simpa [insertOne, hd] using h
  replace hd : s.deleted p.id = false := by simpa using hd
  have hput : ∀ q, put s.posts p.id (some p) i = some q →
      (i = p.id ∧ q = p ∧ s.deleted p.id = false) ∨ s.posts i = some q := by
    intro q h
    by_cases hi : i = p.id
    · subst hi; rw [put_same] at h; cases h; exact .inl ⟨rfl, rfl, hd⟩
    · rw [put_other _ _ hi] at h; exact .inr h
  cases hn : s.posts p.id with
  | some r => exact hput q (by simpa [insertOne, hd, hn] using h)
  | none =>
    obtain ⟨ev, -, -, h1, -⟩ := insertOne_new (cap := cap) hd hn
    rw [h1] at h
    exact hput q (of_ite_none h)

theorem insertOne_line {cap : Nat} {s : Store} {p : Post} {L : Line} {u : Nat} {t : Tiny}
    (h : t ∈ line (insertOne cap s p) L u) :
    t ∈ line s L u ∨ (u = p.author ∧ L.holds p ∧ t = tiny p) := by
  by_cases hd : s.deleted p.id
  · left; simpa [insertOne, hd] using h
  replace hd : s.deleted p.id = false := by simpa using hd
  cases hn : s.posts p.id with
  | some r => left; cases L <;> simpa [insertOne, hd, hn, line] using h
  | none =>
    obtain ⟨ev, -, -, -, h1, -⟩ := insertOne_new (cap := cap) hd hn
    rw [h1] at h
    split at h
    · rename_i hu
      rcases push_mem h with rfl | h
      · exact .inr ⟨hu.1, takes_holds hu.2, rfl⟩
      · exact .inl h
    · exact .inl h

theorem insertOne_flags (cap : Nat) (s : Store) (p : Post) :
    (insertOne cap s p).deleted = s.deleted ∧ (insertOne cap s p).ready = s.ready := by
  unfold insertOne; split
  · exact ⟨rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem insertOne_sorted {cap : Nat} {s : Store} {p : Post} (hr : s.ready) {L : Line} {u : Nat}
    (h : Sorted (line s L u)) : Sorted (line (insertOne cap s p) L u) := by
  by_cases hd : s.deleted p.id
  · simpa [insertOne, hd] using h
  replace hd : s.deleted p.id = false := by simpa using hd
  cases hn : s.posts p.id with
  | some r => cases L <;> simpa [insertOne, hd, hn, line] using h
  | none =>
    obtain ⟨ev, -, -, -, h1, -⟩ := insertOne_new (cap := cap) hd hn
    rw [h1]
    split
    · rw [hr]; exact push_sorted h _
    · exact h

theorem insertOne_zero {cap : Nat} {s : Store} {p : Post} (ha : p.author ≠ 0) (L : Line) :
    line (insertOne cap s p) L 0 = line s L 0 := by
  by_cases hd : s.deleted p.id
  · simp [insertOne, hd]
  replace hd : s.deleted p.id = false := by simpa using hd
  cases hn : s.posts p.id with
  | some r => cases L <;> simp [insertOne, hd, hn, line]
  | none =>
    obtain ⟨ev, -, -, -, h1, -⟩ := insertOne_new (cap := cap) hd hn
    rw [h1, ite_eq_right (fun h => ha h.1.symm)]

/-- What holds in every reachable state, however many posts anybody writes. -/
structure Base (E : Env) (w : World) : Prop where
  posts : ∀ i p, w.store.posts i = some p → p.id = i ∧ p ∈ w.offered
  offered : ∀ p ∈ w.offered, E.post p.id = p ∧ p.author ≠ 0
  origin : ∀ L u, u ≠ 0 → ∀ t ∈ line w.store L u, ∃ p ∈ w.offered, t = tiny p ∧ p.author = u ∧
    L.holds p ∧ w.swept (u % 5) - E.ret ≤ p.created ∧ p.created ≤ w.swept (u % 5) + E.gap + 5
  sorted : w.store.ready → ∀ L u, u ≠ 0 → Sorted (line w.store L u)
  dead : ∀ i ∈ w.dead, w.store.posts i = none ∧
    (w.store.deleted i ∨ (E.post i).created < w.clock - E.ret)
  tomb : ∀ i, w.store.deleted i → i ∈ w.dead
  log : ∀ t ∈ w.store.originals 0, (E.post t.id).created ≤ t.created
  zero : w.store.secondary 0 = [] ∧ w.store.videos 0 = []
  swept : ∀ k, w.swept k ≤ w.clock

theorem Base.insert {E : Env} {w : World} (b : Base E w) {now : Int} {p : Post}
    (ht : w.clock ≤ now) (hp : E.post p.id = p) (ha : p.author ≠ 0)
    (hg : now - w.swept (p.author % 5) ≤ E.gap) : Base E (w.insert E now p) := by
  unfold World.insert
  split
  · rename_i hadm
    simp only [admissible, decide_eq_true_eq] at hadm
    obtain ⟨f1, f2⟩ := insertOne_flags E.cap w.store p
    have sw := b.swept (p.author % 5)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i q h
      rcases insertOne_posts h with ⟨h1, h2, -⟩ | h
      · subst h1 h2; exact ⟨rfl, by simp⟩
      · obtain ⟨h1, h2⟩ := b.posts i q h; exact ⟨h1, by simp [h2]⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hp, ha⟩
      · exact b.offered q hq
    · intro L u hu t h
      rcases insertOne_line h with h | ⟨h1, h2, h3⟩
      · obtain ⟨q, hq, h⟩ := b.origin L u hu t h; exact ⟨q, by simp [hq], h⟩
      · subst h1; exact ⟨p, by simp, h3, rfl, h2, by dsimp only; omega, by dsimp only; omega⟩
    · intro hr L u hu
      have hr : w.store.ready := by rw [← f2]; exact hr
      exact insertOne_sorted hr (b.sorted hr L u hu)
    · intro i hi
      obtain ⟨h1, h2⟩ := b.dead i hi
      have h3 : (insertOne E.cap w.store p).deleted i ∨ (E.post i).created < now - E.ret := by
        rw [f1]; rcases h2 with h2 | h2
        · exact .inl h2
        · right; omega
      refine ⟨?_, h3⟩
      cases h : (insertOne E.cap w.store p).posts i with
      | none => rfl
      | some q =>
        rcases insertOne_posts h with ⟨h4, -, h5⟩ | h
        · subst h4
          rcases h2 with h2 | h2
          · simp [h5] at h2
          · rw [hp] at h2; omega
        · simp [h1] at h
    · intro i hi; exact b.tomb i (by simpa [f1] using hi)
    · intro t h; have e := insertOne_zero (cap := E.cap) (s := w.store) ha .originals
      simp only [line] at e; exact b.log t (e ▸ h)
    · exact ⟨(insertOne_zero ha .secondary).trans b.zero.1, (insertOne_zero ha .videos).trans b.zero.2⟩
    · intro k; have := b.swept k; dsimp only; omega
  · exact { b with
      dead := fun i hi => by
        obtain ⟨h1, h2⟩ := b.dead i hi
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact .inl h2
        · right; dsimp only; omega
      swept := fun k => by have := b.swept k; dsimp only; omega }

theorem markDeleted_line {s : Store} {i : Nat} {t : Int} {L : Line} {u : Nat} (hu : u ≠ 0) :
    line (markDeleted s i t) L u = line s L u := by
  cases L <;> simp [markDeleted, line, put_other, hu]

theorem Base.delete {E : Env} {w : World} (b : Base E w) {i : Nat} {t : Int}
    (ht : (E.post i).created ≤ t) :
    Base E { w with store := markDeleted w.store i t, dead := i :: w.dead } := by
  refine ⟨?_, b.offered, ?_, ?_, ?_, ?_, ?_, b.zero, b.swept⟩
  · intro j p h
    by_cases hj : j = i
    · simp [markDeleted, hj, put_same] at h
    · exact b.posts j p (by simpa [markDeleted, put_other, hj] using h)
  · intro L u hu x h; exact b.origin L u hu x (by simpa [markDeleted_line hu] using h)
  · intro hr L u hu; simpa [markDeleted_line hu] using b.sorted hr L u hu
  · intro j hj
    by_cases h : j = i
    · simp [markDeleted, h, put_same]
    · simpa [markDeleted, h, put_other] using b.dead j (by simpa [h] using hj)
  · intro j hj
    by_cases h : j = i
    · simp [h]
    · exact List.mem_cons_of_mem _ (b.tomb j (by simpa [markDeleted, h, put_other] using hj))
  · intro x hx
    simp only [markDeleted, put_same, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact b.log x hx
    · subst hx; exact ht

theorem Base.start {E : Env} {w : World} (b : Base E w) {s : Store} (hs : SortOf w.store s) :
    Base E { w with store := s } := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨?_, b.offered, ?_, fun _ L u _ => (h4 L u).2, ?_, ?_, ?_, ?_, b.swept⟩
  · simpa [h1] using b.posts
  · intro L u hu t h; exact b.origin L u hu t ((h4 L u).1.mem_iff.1 h)
  · simpa [h1, h2] using b.dead
  · simpa [h2] using b.tomb
  · intro t h; exact b.log t ((h4 .originals 0).1.mem_iff.1 h)
  · have e2 := (h4 .secondary 0).1
    have e3 := (h4 .videos 0).1
    simp only [line, b.zero.1, b.zero.2, List.perm_nil] at e2 e3
    exact ⟨e2, e3⟩

theorem mem_logged {now ret : Int} {l : List Tiny} {i : Nat}
    (h : i ∈ (l.takeWhile (expired now ret)).map Tiny.id) :
    ∃ t ∈ l, t.id = i ∧ t.created < now - ret := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  have := List.all_eq_true.1 (List.all_takeWhile (p := expired now ret) (l := l)) t ht
  simp only [expired, decide_eq_true_eq] at this
  exact ⟨t, (List.takeWhile_sublist _).mem ht, rfl, by omega⟩

theorem Base.trim {E : Env} {w : World} (b : Base E w) {now : Int} {k : Nat} {us : List Nat}
    (ht : w.clock ≤ now) (hr : w.store.ready) (hc : Covers us w.store) :
    Base E { w with store := trimStore E.cap now E.ret k us w.store, clock := now, swept := resweep w.swept k now } := by
  obtain ⟨gone, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    trimStore_spec (cap := E.cap) (now := now) (ret := E.ret) (k := k) hc b.zero.1 b.zero.2
  have sub : ∀ L u, u ≠ 0 →
      (line (trimStore E.cap now E.ret k us w.store) L u).Sublist (line w.store L u) := by
    intro L u hu; rw [h2 L u hu]; split
    · exact (trim_suffix ..).sublist
    · exact List.Sublist.refl _
  refine ⟨?_, b.offered, ?_, ?_, ?_, ?_, ?_, ⟨h4, h5⟩, ?_⟩
  · intro i p h; dsimp only at h; rw [h6] at h; exact b.posts i p (of_ite_none h)
  · intro L u hu t h
    obtain ⟨p, hp, a1, a2, a3, a4, a5⟩ := b.origin L u hu t ((sub L u hu).mem h)
    have sw := b.swept (u % 5)
    refine ⟨p, hp, a1, a2, a3, ?_, ?_⟩
    · dsimp only [resweep] at h ⊢
      split
      · rename_i e
        rw [h2 L u hu, ite_eq_left e] at h
        have := (trim_spec (cap := E.cap) (now := now) (ret := E.ret)
          (b.sorted hr L u hu)).2.1 t h
        subst a1; simp only [tiny] at this; omega
      · exact a4
    · dsimp only [resweep]; split <;> omega
  · intro _ L u hu; exact (b.sorted hr L u hu).sublist (sub L u hu)
  · intro i hi
    obtain ⟨a, c⟩ := b.dead i hi
    dsimp only
    refine ⟨by rw [h6, a]; simp, ?_⟩
    rw [h7]
    split
    · rename_i hl
      obtain ⟨t, a1, a2, a3⟩ := mem_logged hl
      have := b.log t a1
      subst a2; right; omega
    · rcases c with c | c
      · exact .inl c
      · right; omega
  · intro i hi
    dsimp only at hi; rw [h7] at hi
    split at hi
    · simp at hi
    · exact b.tomb i hi
  · intro t h
    dsimp only at h; rw [h3] at h
    exact b.log t ((List.dropWhile_suffix _).sublist.mem h)
  · intro j; have := b.swept j; dsimp only [resweep]; split <;> omega

theorem reach_base {E : Env} {w : World} (h : Reach E w) : Base E w := by
  induction h with
  | boot =>
    refine ⟨by simp, by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
    intro L u _ t h; cases L <;> simp [line] at h
  | insert _ now p ht hp ha hg ih => exact ih.insert ht hp ha hg
  | delete _ i t ht ih => exact ih.delete ht
  | start _ s hs ih => exact ih.start hs
  | trim _ now k us ht hr hc ih => exact ih.trim ht hr hc

/-! ## When the store is exact

`Paced` says one author never has more than `cap` distinct posts of one line's kind created within
one retention window plus trim gap plus the 5 seconds of allowed clock skew. At published values:
5000 posts in 48 hours, 10 minutes and 5 seconds. Other authors are unrestricted. -/

def Paced (E : Env) (offered : List Post) (a : Nat) : Prop :=
  ∀ (L : Line) (lo : Int) (ps : List Post), (∀ p ∈ ps, p ∈ offered) → (ps.map Post.id).Nodup →
    (∀ p ∈ ps, p.author = a ∧ L.holds p ∧ lo ≤ p.created ∧
      p.created ≤ lo + E.ret + E.gap + 5) → ps.length ≤ E.cap

theorem Paced.mono {E : Env} {xs ys : List Post} {a : Nat} (h : Paced E ys a)
    (hs : ∀ p ∈ xs, p ∈ ys) : Paced E xs a :=
  fun L lo ps h1 h2 h3 => h L lo ps (fun p hp => hs p (h1 p hp)) h2 h3

/-- Lines that must list `p` whatever arrived before it. A repost whose video is only on its source
is listed as a video or not depending on arrival order, so nothing is promised for it. -/
def Line.owes : Line → Post → Bool
  | .originals, p => isOriginal p
  | .secondary, p => !isOriginal p
  | .videos, p => !p.isReply && p.hasVideo

theorem owes_takes {posts : Nat → Option Post} {p : Post} {L : Line} (h : L.owes p) :
    L.takes posts p := by
  cases L <;> simp_all [Line.owes, Line.takes, videoEligible]

structure Exact (E : Env) (w : World) (a : Nat) : Prop where
  nodup : ∀ L, ((line w.store L a).map Tiny.id).Nodup
  entry : ∀ L, ∀ t ∈ line w.store L a, (w.store.posts t.id).isSome ∨ t.id ∈ w.dead ∨
    t.created < w.clock - E.ret
  listed : ∀ p, w.store.posts p.id = some p → p.author = a → ∀ L : Line, L.owes p →
    tiny p ∈ line w.store L a
  kept : ∀ p ∈ w.offered, p.author = a → w.store.posts p.id = some p ∨ p.id ∈ w.dead ∨
    p.created < w.clock - E.ret

theorem Base.origin' {E : Env} {w : World} (b : Base E w) {L : Line} {u : Nat} (hu : u ≠ 0)
    {t : Tiny} (h : t ∈ line w.store L u) :
    E.post t.id ∈ w.offered ∧ (E.post t.id).id = t.id ∧ (E.post t.id).created = t.created ∧
    (E.post t.id).author = u ∧ L.holds (E.post t.id) ∧
    w.swept (u % 5) - E.ret ≤ t.created ∧ t.created ≤ w.swept (u % 5) + E.gap + 5 := by
  obtain ⟨p, hp, rfl, h2, h3, h4, h5⟩ := b.origin L u hu t h
  have e := (b.offered p hp).1
  simp only [tiny, e]
  exact ⟨hp, trivial, trivial, h2, h3, h4, h5⟩

/-- Pacing turns into a length bound, with room for any extra post not yet listed. -/
theorem Base.length_le {E : Env} {w : World} (b : Base E w) {a : Nat} (ha : a ≠ 0) {L : Line}
    (hn : ((line w.store L a).map Tiny.id).Nodup) {offered : List Post}
    (hp : Paced E offered a) (hs : ∀ p ∈ w.offered, p ∈ offered) (extra : List Post)
    (h1 : ∀ p ∈ extra, p ∈ offered ∧ p.author = a ∧ L.holds p ∧
      w.swept (a % 5) - E.ret ≤ p.created ∧ p.created ≤ w.swept (a % 5) + E.gap + 5)
    (h2 : (extra.map Post.id).Nodup)
    (h3 : ∀ p ∈ extra, p.id ∉ (line w.store L a).map Tiny.id) :
    extra.length + (line w.store L a).length ≤ E.cap := by
  have ids : ((line w.store L a).map fun t => E.post t.id).map Post.id =
      (line w.store L a).map Tiny.id := by
    rw [List.map_map]; exact List.map_congr_left fun t ht => (b.origin' ha ht).2.1
  have := hp L (w.swept (a % 5) - E.ret) (extra ++ (line w.store L a).map fun t => E.post t.id)
    ?_ ?_ ?_
  · simpa using this
  · intro p h
    rcases List.mem_append.1 h with h | h
    · exact (h1 p h).1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact hs _ (b.origin' ha ht).1
  · rw [List.map_append, ids]
    refine List.nodup_append.2 ⟨h2, hn, ?_⟩
    intro i hi j hj e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    exact h3 p hp (e ▸ hj)
  · intro p h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨-, a1, a2, a3, a4⟩ := h1 p h; exact ⟨a1, a2, a3, by omega⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      obtain ⟨-, -, a1, a2, a3, a4, a5⟩ := b.origin' ha ht
      exact ⟨a2, a3, by omega, by omega⟩

theorem Exact.insert {E : Env} {w : World} (b : Base E w) {a : Nat} (ha0 : a ≠ 0)
    (x : Exact E w a) {now : Int} {p : Post} (ht : w.clock ≤ now) (hp : E.post p.id = p)
    (ha : p.author ≠ 0) (hg : now - w.swept (p.author % 5) ≤ E.gap)
    (hpace : Paced E (w.insert E now p).offered a) : Exact E (w.insert E now p) a := by
  unfold World.insert at hpace ⊢
  split
  · rename_i hadm
    rw [ite_eq_left hadm] at hpace
    simp only [admissible, decide_eq_true_eq] at hadm
    have sw := b.swept (p.author % 5)
    by_cases hd : w.store.deleted p.id
    · -- a tombstone blocks the insert
      have e : insertOne E.cap w.store p = w.store := by simp [insertOne, hd]
      rw [e]
      refine ⟨x.nodup, fun L t h => ?_, x.listed, fun q hq hqa => ?_⟩
      · rcases x.entry L t h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · right; right; dsimp only; omega
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact .inr (.inl (b.tomb _ hd))
        · rcases x.kept q hq hqa with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · right; right; dsimp only; omega
    replace hd : w.store.deleted p.id = false := by simpa using hd
    cases hn : w.store.posts p.id with
    | some r =>
      -- redelivery of a stored post rewrites the same payload
      have hr : r = p := by
        obtain ⟨h1, h2⟩ := b.posts _ _ hn
        have := (b.offered r h2).1; rw [h1, hp] at this; exact this.symm
      subst hr
      have e1 : (insertOne E.cap w.store r).posts = w.store.posts := by
        funext i
        by_cases hi : i = r.id
        · subst hi; simp [insertOne, hd, hn, put_same]
        · simp [insertOne, hd, hn, put_other, hi]
      have e2 : ∀ L u, line (insertOne E.cap w.store r) L u = line w.store L u := by
        intro L u; cases L <;> simp [insertOne, hd, hn, line]
      refine ⟨fun L => by simpa [e2] using x.nodup L, fun L t h => ?_, ?_, fun q hq hqa => ?_⟩
      · dsimp only at h ⊢
        rw [e2] at h; rw [e1]
        rcases x.entry L t h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · right; right; omega
      · intro q hq hqa L hL
        dsimp only at hq ⊢
        rw [e1] at hq; rw [e2]; exact x.listed q hq hqa L hL
      · dsimp only; rw [e1]
        rcases List.mem_cons.1 hq with rfl | hq
        · exact .inl hn
        · rcases x.kept q hq hqa with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · right; right; omega
    | none =>
      obtain ⟨ev, -, -, h1, h2, h3⟩ := insertOne_new (cap := E.cap) hd hn
      by_cases hau : a = p.author
      · -- the author of interest: the ID is unlisted and there is room, so nothing is evicted
        subst hau
        have fresh : ∀ L, p.id ∉ (line w.store L p.author).map Tiny.id := by
          intro L hm
          obtain ⟨t, htm, e⟩ := List.mem_map.1 hm
          have o := (b.origin' ha htm).2.2.1
          rw [e, hp] at o
          rcases x.entry L t htm with h | h | h
          · rw [e, hn] at h; simp at h
          · rw [e] at h
            rcases (b.dead _ h).2 with h | h
            · simp [hd] at h
            · rw [hp] at h; omega
          · omega
        have room : ∀ L : Line, L.holds p → (line w.store L p.author).length < E.cap := by
          intro L hL
          have := b.length_le ha (x.nodup L) hpace (fun q hq => by simp [hq]) [p]
            (by simp only [List.mem_singleton, forall_eq]
                exact ⟨by simp, trivial, hL, by omega, by omega⟩)
            (by simp) (by simpa using fresh L)
          simp at this; omega
        have none' : ev = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
          obtain ⟨L, hL, hi⟩ := (h3 i).1 hi
          rw [(push_room (room L (takes_holds hL)) _).1] at hi; simp at hi
        subst none'
        have keep : ∀ L t, t ∈ line w.store L p.author →
            t ∈ line (insertOne E.cap w.store p) L p.author := by
          intro L t h
          rw [h2]; split
          · rename_i hL
            exact (push_room_perm (room L (takes_holds hL.2)) _).mem_iff.2 (by simp [h])
          · exact h
        have old : ∀ i, i ≠ p.id →
            (insertOne E.cap w.store p).posts i = w.store.posts i := by
          intro i hi; rw [h1]; simp [put_other, hi]
        have new : (insertOne E.cap w.store p).posts p.id = some p := by
          rw [h1]; simp [put_same]
        refine ⟨fun L => ?_, fun L t h => ?_, ?_, fun q hq hqa => ?_⟩
        · dsimp only; rw [h2]; split
          · rename_i hL
            refine ((push_room_perm (room L (takes_holds hL.2)) (tiny p)).map
              Tiny.id).nodup_iff.2 ?_
            exact List.nodup_cons.2 ⟨fresh L, x.nodup L⟩
          · exact x.nodup L
        · dsimp only at h ⊢
          by_cases hi : t.id = p.id
          · left; rw [hi, new]; rfl
          · rw [old _ hi]
            rcases insertOne_line h with h | ⟨-, -, rfl⟩
            · rcases x.entry L t h with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · right; right; omega
            · exact absurd rfl hi
        · intro q hq hqa L hL
          dsimp only at hq ⊢
          by_cases hi : q.id = p.id
          · rw [hi, new] at hq; cases hq
            rw [h2, ite_eq_left ⟨rfl, owes_takes hL⟩]
            exact (push_room_perm (room L (takes_holds (owes_takes (posts := w.store.posts) hL)))
              _).mem_iff.2 (by simp)
          · rw [old _ hi] at hq; exact keep L _ (x.listed q hq hqa L hL)
        · dsimp only
          rcases List.mem_cons.1 hq with rfl | hq
          · exact .inl new
          · by_cases hi : q.id = p.id
            · have e1 := (b.offered q hq).1
              rw [hi, hp] at e1; subst e1; exact .inl new
            · rw [old _ hi]
              rcases x.kept q hq hqa with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · right; right; omega
      · -- another author's insert can only evict that author's posts
        have same : ∀ L, line (insertOne E.cap w.store p) L a = line w.store L a := by
          intro L; rw [h2, ite_eq_right (fun h => hau h.1)]
        have old : ∀ i, (E.post i).author = a →
            (insertOne E.cap w.store p).posts i = w.store.posts i := by
          intro i hi
          have hne : i ≠ p.id := by rintro rfl; rw [hp] at hi; exact hau hi.symm
          rw [h1, put_other _ _ hne, ite_eq_right]
          intro hev
          obtain ⟨L, -, h⟩ := (h3 i).1 hev
          rcases push_evicts_mem h with h | h
          · exact hne h
          · obtain ⟨t, htm, rfl⟩ := List.mem_map.1 h
            exact hau (hi.symm.trans (b.origin' ha htm).2.2.2.1)
        refine ⟨fun L => by simpa [same] using x.nodup L, fun L t h => ?_, ?_, fun q hq hqa => ?_⟩
        · dsimp only at h ⊢
          rw [same] at h
          rw [old _ (b.origin' ha0 h).2.2.2.1]
          rcases x.entry L t h with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · right; right; omega
        · intro q hq hqa L hL
          dsimp only at hq ⊢
          rw [same]
          rcases insertOne_posts hq with ⟨-, h, -⟩ | h
          · subst h; exact absurd hqa.symm hau
          · exact x.listed q h hqa L hL
        · dsimp only
          rcases List.mem_cons.1 hq with rfl | hq
          · exact absurd hqa.symm hau
          · rw [old _ (by rw [(b.offered q hq).1]; exact hqa)]
            rcases x.kept q hq hqa with h | h | h
            · exact .inl h
            · exact .inr (.inl h)
            · right; right; omega
  · refine ⟨x.nodup, fun L t h => ?_, x.listed, fun q hq hqa => ?_⟩
    · rcases x.entry L t h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · right; right; dsimp only; omega
    · rcases x.kept q hq hqa with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · right; right; dsimp only; omega

theorem Exact.delete {E : Env} {w : World} {a : Nat} (ha0 : a ≠ 0) (x : Exact E w a) (i : Nat)
    (t : Int) :
    Exact E { w with store := markDeleted w.store i t, dead := i :: w.dead } a := by
  refine ⟨fun L => by simpa [markDeleted_line ha0] using x.nodup L, fun L y h => ?_, ?_, ?_⟩
  · dsimp only at h ⊢
    rw [markDeleted_line ha0] at h
    by_cases hi : y.id = i
    · simp [hi]
    · rcases x.entry L y h with h | h | h
      · left; simpa [markDeleted, put_other, hi] using h
      · right; left; simp [h]
      · exact .inr (.inr h)
  · intro q hq hqa L hL
    dsimp only at hq ⊢
    rw [markDeleted_line ha0]
    by_cases hi : q.id = i
    · simp [markDeleted, hi, put_same] at hq
    · exact x.listed q (by simpa [markDeleted, put_other, hi] using hq) hqa L hL
  · intro q hq hqa
    dsimp only
    by_cases hi : q.id = i
    · simp [hi]
    · rcases x.kept q hq hqa with h | h | h
      · left; simpa [markDeleted, put_other, hi] using h
      · right; left; simp [h]
      · exact .inr (.inr h)

theorem Exact.start {E : Env} {w : World} {a : Nat} (x : Exact E w a) {s : Store}
    (hs : SortOf w.store s) : Exact E { w with store := s } a := by
  obtain ⟨h1, -, -, h4⟩ := hs
  refine ⟨fun L => (((h4 L a).1.map _).nodup_iff).2 (x.nodup L), fun L t h => ?_, ?_, ?_⟩
  · dsimp only; rw [h1]; exact x.entry L t ((h4 L a).1.mem_iff.1 h)
  · intro q hq hqa L hL
    dsimp only at hq ⊢; rw [h1] at hq; exact (h4 L a).1.mem_iff.2 (x.listed q hq hqa L hL)
  · dsimp only; rw [h1]; exact x.kept

theorem Exact.trim {E : Env} {w : World} (b : Base E w) {a : Nat} (ha0 : a ≠ 0)
    (x : Exact E w a) (hpace : Paced E w.offered a) {now : Int} {k : Nat} {us : List Nat}
    (ht : w.clock ≤ now) (hc : Covers us w.store) :
    Exact E { w with store := trimStore E.cap now E.ret k us w.store, clock := now, swept := resweep w.swept k now } a := by
  obtain ⟨gone, -, h2, -, -, -, h6, -, h8⟩ :=
    trimStore_spec (cap := E.cap) (now := now) (ret := E.ret) (k := k) hc b.zero.1 b.zero.2
  have len : ∀ L, (line w.store L a).length ≤ E.cap := by
    intro L
    have := b.length_le ha0 (x.nodup L) hpace (fun _ h => h) [] (by simp) (by simp) (by simp)
    simpa using this
  have sub : ∀ L, (line (trimStore E.cap now E.ret k us w.store) L a).Sublist
      (line w.store L a) := by
    intro L; rw [h2 L a ha0]; split
    · exact (trim_suffix ..).sublist
    · exact List.Sublist.refl _
  -- a payload of this author is only removed after it expires, or if it was deleted
  have lost : ∀ i ∈ gone, (E.post i).author = a →
      w.store.posts i = none ∨ (E.post i).created < now - E.ret := by
    intro i hi hia
    rcases (h8 i).1 hi with h | ⟨L, u, hu, -, h⟩
    · obtain ⟨t, a1, rfl, a3⟩ := mem_logged h
      have := b.log t a1; right; omega
    · have hm : i ∈ (line w.store L u).map Tiny.id := by
        rw [← popped_append E.cap now E.ret]; exact List.mem_append_left _ h
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, -, o1, o2, -⟩ := b.origin' hu htm
      have : u = a := o2.symm.trans hia
      subst this
      obtain ⟨t', m, e, c⟩ := popped_expired (len L) h
      have := (b.origin' hu m).2.2.1
      rw [e] at this; right; omega
  refine ⟨fun L => (x.nodup L).sublist ((sub L).map _), fun L t h => ?_, ?_, fun q hq hqa => ?_⟩
  · dsimp only at h ⊢
    have h := (sub L).mem h
    obtain ⟨-, -, o1, o2, -⟩ := b.origin' ha0 h
    rw [h6]
    by_cases hi : t.id ∈ gone
    · rcases x.entry L t h with e | e | e
      · rcases lost _ hi o2 with l | l
        · simp [l] at e
        · right; right; omega
      · exact .inr (.inl e)
      · right; right; omega
    · rw [ite_eq_right hi]
      rcases x.entry L t h with e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · right; right; omega
  · intro q hq hqa L hL
    dsimp only at hq ⊢
    rw [h6] at hq
    have hg : q.id ∉ gone := fun h => by simp [h] at hq
    have hm := x.listed q (of_ite_none hq) hqa L hL
    rw [h2 L a ha0]; split
    · rename_i hk
      have hi : q.id ∈ (line w.store L a).map Tiny.id := List.mem_map_of_mem (f := Tiny.id) hm
      rw [← popped_append E.cap now E.ret] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact absurd ((h8 _).2 (.inr ⟨L, a, ha0, hk, hi⟩)) hg
      · obtain ⟨t, h1, e⟩ := List.mem_map.1 hi
        have o1 := (b.origin' ha0 ((trim_suffix ..).sublist.mem h1)).2.2.1
        have o2 := (b.origin' ha0 hm).2.2.1
        have : t = tiny q := by
          cases t; simp only [tiny, Tiny.mk.injEq] at *; subst e; exact ⟨rfl, by omega⟩
        exact this ▸ h1
    · exact hm
  · dsimp only
    rw [h6]
    have e := (b.offered q hq).1
    rcases x.kept q hq hqa with h | h | h
    · by_cases hi : q.id ∈ gone
      · rcases lost _ hi (by rw [e]; exact hqa) with l | l
        · simp [l] at h
        · rw [e] at l; exact .inr (.inr l)
      · rw [ite_eq_right hi]; exact .inl h
    · exact .inr (.inl h)
    · right; right; omega

theorem insert_offered {E : Env} {now : Int} {p : Post} {w : World} :
    ∀ q ∈ w.offered, q ∈ (w.insert E now p).offered := by
  intro q hq; unfold World.insert; split <;> simp [hq]

/-- **Exact store.** Whatever the order, repetition or lateness of events, and whatever other
authors do, an author within pace has no post listed twice, no lost post, and every stored post on
each line it belongs to. -/
theorem reach_exact {E : Env} {w : World} (h : Reach E w) {a : Nat} (ha : a ≠ 0)
    (hp : Paced E w.offered a) : Exact E w a := by
  induction h with
  | boot =>
    refine ⟨fun L => by cases L <;> simp [line], fun L t h => ?_, by simp, by simp⟩
    cases L <;> simp [line] at h
  | insert h now p ht hq hpa hg ih =>
    exact (ih (hp.mono insert_offered)).insert (reach_base h) ha ht hq hpa hg hp
  | delete _ i t _ ih => exact (ih hp).delete ha i t
  | start _ s hs ih => exact (ih hp).start hs
  | trim h now k us ht _ hc ih => exact (ih hp).trim (reach_base h) ha hp ht hc

/-! ## The service (`get_in_network_posts`, thunder_service.rs:154-342) -/

/-- Constants of config.rs. Small values are used only to run the source against the model. -/
structure Limits where
  cap : Nat := 5000
  scan : Nat := 500
  originals : Nat := 50
  replies : Nat := 30
  videos : Nat := 100
  posts : Nat := 1200
  videoPosts : Nat := 600
  input : Nat := 10000

/-- `BLACKLISTED_USER_IDS`. -/
def blocked : List Nat := [1720665183188922368, 1909390269533011968, 1999031187604717568]

structure Request where
  viewer : Nat
  following : List Nat
  excluded : List Nat := []
  maxResults : Nat := 0
  video : Bool := false
  maxPosts : Option Nat := none
  maxReplies : Option Nat := none

namespace Request
variable (l : Limits) (q : Request)

/-- Zero means the default. A positive request is not capped by the service. -/
def size : Nat := if 0 < q.maxResults then q.maxResults
  else if q.video then l.videoPosts else l.posts
def perOriginal : Nat := (q.maxPosts.map (min · l.originals)).getD l.originals
def perSecondary : Nat := (q.maxReplies.map (min · l.replies)).getD l.replies
/-- Duplicates go first, then the list is cut, then blocked accounts go. -/
def users : List Nat := requestUsers l.input blocked q.following
/-- Only the first 10,000 exclusions are read. -/
def read (now ret : Int) : Read := ⟨now, ret, q.viewer, q.excluded.take l.input⟩
end Request

/-- The pool before the final sort. `r₁` and `r₂` count authors visited before a timeout. The
published timeout is 0, which disables it: then both are the number of authors. -/
def pool (l : Limits) (s : Store) (now ret : Int) (q : Request) (r₁ r₂ : Nat) : List Post :=
  if q.video then ((q.users l).take r₁).flatMap fun u =>
    scanUser s.posts (q.read l now ret) l.scan l.videos [] (s.videos u)
  else allPosts s (q.read l now ret) l.scan (q.perOriginal l) (q.perSecondary l) (q.users l) r₁ r₂

/-- A reply: `score_recent` sorts by time, unstably, and cuts. -/
def Replies (l : Limits) (s : Store) (now ret : Int) (q : Request) (r₁ r₂ : Nat)
    (out : List Post) : Prop :=
  TopK Post.created (q.size l) (pool l s now ret q r₁ r₂) out

/-- What a post must satisfy to be served. -/
structure Servable (l : Limits) (s : Store) (now ret : Int) (q : Request) (p : Post) : Prop where
  stored : s.posts p.id = some p
  followed : p.author ∈ q.following
  unblocked : p.author ∉ blocked
  fresh : now - ret ≤ p.created
  unseen : p.id ∉ q.excluded.take l.input
  others : selfRepost q.viewer p = false
  kind : if q.video then p.isReply = false
    else isOriginal p = false → replyOk s.posts (q.users l) p

theorem mem_users {l : Limits} {q : Request} {u : Nat} (h : u ∈ q.users l) :
    u ∈ q.following ∧ u ∉ blocked := by
  have h := List.mem_filter.1 h
  exact ⟨(dedupBy_sublist id [] q.following).mem (List.mem_of_mem_take h.1), by simpa using h.2⟩

theorem users_nodup (l : Limits) (q : Request) : (q.users l).Nodup := by
  have h := dedupBy_nodup id [] q.following
  simp only [List.map_id] at h
  exact (h.sublist (List.take_sublist ..)).sublist List.filter_sublist

/-- One author's slice of one line. -/
theorem scan_servable {E : Env} {w : World} (b : Base E w) {r : Read} {scan per u : Nat}
    {fl : List Nat} {L : Line} (hu : u ≠ 0) {p : Post}
    (h : p ∈ scanUser w.store.posts r scan per fl (line w.store L u)) :
    w.store.posts p.id = some p ∧ p.author = u ∧ L.holds p ∧ r.now - r.ret ≤ p.created ∧
    p.id ∉ r.excluded ∧ selfRepost r.viewer p = false ∧
    (fl ≠ [] → replyOk w.store.posts fl p) := by
  obtain ⟨⟨t, ht, h1, h2, h3⟩, h4, h5⟩ := scanUser_mem h
  obtain ⟨e, ho⟩ := b.posts _ _ h1
  have o := b.origin' hu ht
  have ep : E.post t.id = p := by rw [← e]; exact (b.offered p ho).1
  rw [ep] at o
  exact ⟨e ▸ h1, o.2.2.2.1, o.2.2.2.2.1, by rw [o.2.2.1]; exact h2, e ▸ h3, h4, h5⟩

theorem mem_pool {l : Limits} {s : Store} {now ret : Int} {q : Request} {r₁ r₂ : Nat} {p : Post}
    (h : p ∈ pool l s now ret q r₁ r₂) : ∃ u ∈ q.users l,
    if q.video then p ∈ scanUser s.posts (q.read l now ret) l.scan l.videos [] (line s .videos u)
    else p ∈ scanUser s.posts (q.read l now ret) l.scan (q.perOriginal l) []
        (line s .originals u) ∨
      p ∈ scanUser s.posts (q.read l now ret) l.scan (q.perSecondary l) (q.users l)
        (line s .secondary u) := by
  unfold pool at h
  split at h
  · rename_i hv
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h
    exact ⟨u, List.mem_of_mem_take hu, by rw [ite_eq_left hv]; exact h⟩
  · rename_i hv
    simp only [ite_eq_right hv]
    unfold allPosts at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h
      exact ⟨u, List.mem_of_mem_take hu, .inl h⟩
    · split at h
      · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h
        exact ⟨u, List.mem_of_mem_take hu, .inr h⟩
      · simp at h

theorem pool_servable {E : Env} {w : World} (b : Base E w) {l : Limits} {now : Int}
    {q : Request} (h0 : 0 ∉ q.following) {r₁ r₂ : Nat} {p : Post}
    (h : p ∈ pool l w.store now E.ret q r₁ r₂) : Servable l w.store now E.ret q p := by
  obtain ⟨u, hu, hm⟩ := mem_pool h
  have hf := mem_users hu
  have hu0 : u ≠ 0 := fun e => h0 (e ▸ hf.1)
  split at hm
  · rename_i hv
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := scan_servable b hu0 hm
    exact ⟨a1, a2 ▸ hf.1, a2 ▸ hf.2, a4, a5, a6, by simpa [hv, Line.holds] using a3⟩
  · rename_i hv
    rcases hm with hm | hm
    · obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := scan_servable b hu0 hm
      refine ⟨a1, a2 ▸ hf.1, a2 ▸ hf.2, a4, a5, a6, ?_⟩
      rw [ite_eq_right hv]; intro h; simp [Line.holds, h] at a3
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := scan_servable b hu0 hm
      refine ⟨a1, a2 ▸ hf.1, a2 ▸ hf.2, a4, a5, a6, ?_⟩
      rw [ite_eq_right hv]; exact fun _ => a7 (List.ne_nil_of_mem hu)

/-- **Every reply is sound**, video or not, in every reachable state, for any timeout and any
order of equal times. A post that was ever deleted is never served, even after its tombstone is
trimmed. -/
theorem reply_sound {E : Env} {w : World} (hw : Reach E w) {l : Limits} {now : Int}
    {q : Request} (h0 : 0 ∉ q.following) {r₁ r₂ : Nat} {out : List Post}
    (h : Replies l w.store now E.ret q r₁ r₂ out) :
    out.length ≤ q.size l ∧ out.Pairwise (fun a b => b.created ≤ a.created) ∧
    ∀ p ∈ out, Servable l w.store now E.ret q p ∧ p ∈ w.offered ∧ p.id ∉ w.dead := by
  have b := reach_base hw
  refine ⟨by rw [h.length]; omega, h.sorted, fun p hp => ?_⟩
  have hs := pool_servable b h0 (h.mem hp)
  exact ⟨hs, (b.posts _ _ hs.stored).2, fun hd => by
    have := hs.stored; simp [(b.dead _ hd).1] at this⟩

theorem perOriginal_le (l : Limits) (q : Request) : q.perOriginal l ≤ l.originals := by
  unfold Request.perOriginal; cases q.maxPosts <;> simp <;> omega

theorem perSecondary_le (l : Limits) (q : Request) : q.perSecondary l ≤ l.replies := by
  unfold Request.perSecondary; cases q.maxReplies <;> simp <;> omega

theorem flatMap_only {α β : Type} [DecidableEq α] (f : α → List β) (key : β → α) (a : α) :
    ∀ us : List α, us.Nodup → (∀ u ∈ us, ∀ x ∈ f u, key x = u) →
      ((us.flatMap f).filter fun x => decide (key x = a)).length ≤ (f a).length
  | [], _, _ => by simp
  | u :: us, hn, hk => by
    have hn := List.nodup_cons.1 hn
    have ih := flatMap_only f key a us hn.2 fun v hv => hk v (by simp [hv])
    rw [List.flatMap_cons, List.filter_append, List.length_append]
    by_cases e : u = a
    · subst e
      have : (us.flatMap f).filter (fun x => decide (key x = u)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
        have := hk v (by simp [hv]) x hx
        simp only [decide_eq_true_eq, this]; rintro rfl; exact hn.1 hv
      rw [this]; simpa using List.length_filter_le ..
    · have : (f u).filter (fun x => decide (key x = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hk u (by simp) x hx, e]
      rw [this]; simpa using ih

theorem scanUser_length (posts : Nat → Option Post) (r : Read) (scan per : Nat) (fl : List Nat)
    (tl : List Tiny) : (scanUser posts r scan per fl tl).length ≤ per := by
  unfold scanUser; simp; omega

/-- One author fills at most 50 + 30 places of a feed reply and 100 of a video reply. Requests can
lower the feed limits, never raise them, and cannot change the video limit. -/
theorem reply_per_author {E : Env} {w : World} (hw : Reach E w) {l : Limits} {now : Int}
    {q : Request} (h0 : 0 ∉ q.following) {r₁ r₂ : Nat} {out : List Post}
    (h : Replies l w.store now E.ret q r₁ r₂ out) (a : Nat) :
    (out.filter fun p => decide (p.author = a)).length ≤
      if q.video then l.videos else l.originals + l.replies := by
  have b := reach_base hw
  have nz : ∀ n, ∀ u ∈ (q.users l).take n, u ≠ 0 := fun n u hu e =>
    h0 (e ▸ (mem_users (List.mem_of_mem_take hu)).1)
  obtain ⟨rest, hp, -⟩ := h.split
  have hle : (out.filter fun p => decide (p.author = a)).length ≤
      ((pool l w.store now E.ret q r₁ r₂).filter fun p => decide (p.author = a)).length := by
    rw [← (hp.filter _).length_eq, List.filter_append, List.length_append]; omega
  refine Nat.le_trans hle ?_
  have part : ∀ n L per fl, (((((q.users l).take n).flatMap fun u => scanUser w.store.posts
      (q.read l now E.ret) l.scan per fl (line w.store L u))).filter
        fun p => decide (p.author = a)).length ≤ per := fun n L per fl =>
    Nat.le_trans (flatMap_only _ Post.author a _ ((users_nodup l q).sublist (List.take_sublist ..))
      fun u hu x hx => (scan_servable b (nz n u hu) hx).2.1) (scanUser_length ..)
  unfold pool
  split
  · exact part r₁ .videos l.videos []
  · unfold allPosts
    rw [List.filter_append, List.length_append]
    have h1 := part r₁ .originals (q.perOriginal l) []
    have h2 := part r₂ .secondary (q.perSecondary l) (q.users l)
    have h3 := perOriginal_le l q
    have h4 := perSecondary_le l q
    simp only [line] at h1 h2
    split
    · omega
    · simp only [List.filter_nil, List.length_nil]; omega

theorem Base.consistent {E : Env} {w : World} (b : Base E w) : Consistent
    ⟨fun i => (E.post i).author, fun i => (E.post i).created, fun i => isOriginal (E.post i)⟩
    w.store := by
  refine ⟨fun i p h => ?_, fun u hu t h => ?_, fun u hu t h => ?_, fun u hu t h => ?_⟩
  · obtain ⟨h1, h2⟩ := b.posts i p h
    have := (b.offered p h2).1
    exact ⟨h1, by simp [Facts.Fits, this]⟩
  · have o := b.origin' (L := .originals) hu h; exact ⟨o.2.2.2.1, o.2.2.1, o.2.2.2.2.1⟩
  · have o := b.origin' (L := .secondary) hu h
    exact ⟨o.2.2.2.1, o.2.2.1, by simpa [Line.holds] using o.2.2.2.2.1⟩
  · have o := b.origin' (L := .videos) hu h; exact ⟨o.2.2.2.1, o.2.2.1⟩

theorem scan_nodup {E : Env} {w : World} (b : Base E w) {r : Read} {scan per : Nat}
    {fl : List Nat} {tl : List Tiny} (h : (tl.map Tiny.id).Nodup) :
    ((scanUser w.store.posts r scan per fl tl).map Post.id).Nodup :=
  ((List.reverse_perm _).nodup_iff.2 h).sublist (scanUser_ids b.consistent r scan per fl tl)

/-- **At most once.** No reply repeats a post if every followed author is within pace. -/
theorem reply_nodup {E : Env} {w : World} (hw : Reach E w) {l : Limits} {now : Int}
    {q : Request} (h0 : 0 ∉ q.following) (hp : ∀ a ∈ q.users l, Paced E w.offered a)
    {r₁ r₂ : Nat} {out : List Post} (h : Replies l w.store now E.ret q r₁ r₂ out) :
    (out.map Post.id).Nodup := by
  have b := reach_base hw
  have nz : ∀ u ∈ q.users l, u ≠ 0 := fun u hu e => h0 (e ▸ (mem_users hu).1)
  have stage : ∀ n (r : Read) scan per fl L, ((((q.users l).take n).flatMap fun u =>
      scanUser w.store.posts r scan per fl (line w.store L u)).map Post.id).Nodup := by
    intro n r scan per fl L
    have hu : ((q.users l).take n).Nodup := (users_nodup l q).sublist (List.take_sublist ..)
    have hs : ∀ u ∈ (q.users l).take n, u ∈ q.users l := fun u h => List.mem_of_mem_take h
    generalize (q.users l).take n = us at hu hs
    induction us with
    | nil => simp
    | cons u us ih =>
      have hu := List.nodup_cons.1 hu
      have hq := hs u (by simp)
      rw [List.flatMap_cons, List.map_append]
      refine List.nodup_append.2 ⟨?_, ih hu.2 fun v hv => hs v (by simp [hv]), ?_⟩
      · exact scan_nodup b ((reach_exact hw (nz u hq) (hp u hq)).nodup L)
      · intro i hi j hj e
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
        obtain ⟨v, hv, hy⟩ := List.mem_flatMap.1 hy
        have a1 := scan_servable b (nz u hq) hx
        have a2 := scan_servable b (nz v (hs v (by simp [hv]))) hy
        have : x = y := by
          have := a1.1; rw [e, a2.1] at this; exact (Option.some.inj this).symm
        subst this
        exact hu.1 (a1.2.1.symm.trans a2.2.1 ▸ hv)
  obtain ⟨rest, hperm, -⟩ := h.split
  have : ((pool l w.store now E.ret q r₁ r₂).map Post.id).Nodup := by
    unfold pool
    split
    · exact stage r₁ _ _ _ _ .videos
    · unfold allPosts
      rw [List.map_append]
      refine List.nodup_append.2 ⟨stage r₁ _ _ _ _ .originals, ?_, ?_⟩
      · split
        · exact stage r₂ _ _ _ _ .secondary
        · simp
      · intro i hi j hj e
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
        obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 hx
        split at hy
        · obtain ⟨v, hv, hy⟩ := List.mem_flatMap.1 hy
          have a1 := scan_servable (L := .originals) b (nz u (List.mem_of_mem_take hu)) hx
          have a2 := scan_servable (L := .secondary) b (nz v (List.mem_of_mem_take hv)) hy
          have : x = y := by
            have := a1.1; rw [e, a2.1] at this; exact (Option.some.inj this).symm
          subst this
          have h1 := a1.2.2.1; have h2 := a2.2.2.1
          simp only [Line.holds] at h1 h2; simp [h1] at h2
        · simp at hy
  exact ((hperm.map _).nodup_iff.2 this).sublist
    ((List.sublist_append_left ..).map _)

/-! ### Why a post can be missing -/

namespace Request
/-- The line that answers for `p` in this request. -/
def lineFor (q : Request) (p : Post) : Line :=
  if q.video then .videos else if isOriginal p then .originals else .secondary
def perLine (l : Limits) (q : Request) : Line → Nat
  | .originals => q.perOriginal l
  | .secondary => q.perSecondary l
  | .videos => l.videos
/-- Only the secondary line applies the reply rule. -/
def rule (l : Limits) (q : Request) : Line → List Nat
  | .secondary => q.users l
  | _ => []
end Request

/-- One author's contribution from one line. -/
def slice (l : Limits) (s : Store) (now ret : Int) (q : Request) (L : Line) (u : Nat) :
    List Post :=
  scanUser s.posts (q.read l now ret) l.scan (q.perLine l L) (q.rule l L) (line s L u)

/-- Without a timeout every slice of the request's lines reaches the pool. -/
theorem slice_pool {l : Limits} {s : Store} {now ret : Int} {q : Request} {r₁ r₂ : Nat}
    (h₁ : (q.users l).length ≤ r₁) (h₂ : (q.users l).length ≤ r₂) {p : Post} {u : Nat}
    (hu : u ∈ q.users l) {y : Post} (h : p ∈ slice l s now ret q (q.lineFor y) u) :
    p ∈ pool l s now ret q r₁ r₂ := by
  unfold pool Request.lineFor slice at *
  split at h
  · rename_i hv
    rw [ite_eq_left hv, List.take_of_length_le h₁]
    exact List.mem_flatMap.2 ⟨u, hu, h⟩
  · rename_i hv
    rw [ite_eq_right hv]
    unfold allPosts
    rw [List.take_of_length_le h₁, List.take_of_length_le h₂, List.mem_append]
    split at h
    · exact .inl (List.mem_flatMap.2 ⟨u, hu, h⟩)
    · right
      have h' : p ∈ scanUser s.posts (q.read l now ret) l.scan (q.perSecondary l) (q.users l)
        (s.secondary u) := h
      have : 0 < q.perSecondary l := by
        have := scanUser_length s.posts (q.read l now ret) l.scan (q.perSecondary l) (q.users l)
          (s.secondary u)
        have := List.length_pos_of_mem h'; omega
      rw [ite_eq_left ⟨this, h₁⟩]
      exact List.mem_flatMap.2 ⟨u, hu, h'⟩

theorem take_missing {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a : α}
    (ha : a ∈ l) {n : Nat} (hn : a ∉ l.take n) :
    (l.take n).length = n ∧ ∀ b ∈ l.take n, R b a := by
  have hd : a ∈ l.drop n := by
    rw [← List.take_append_drop n l] at ha
    exact (List.mem_append.1 ha).resolve_left hn
  rw [← List.take_append_drop n l, List.pairwise_append] at h
  refine ⟨?_, fun b hb => h.2.2 b hb a hd⟩
  have := List.length_pos_of_mem hd
  simp at this ⊢; omega

/-- **Every omission has one of three causes.** Take an author within pace and a servable post of
theirs that belongs on the requested line. If startup is done, nothing timed out and the reply
lacks the post, then

1. at least `scan` (500) other unexpired, unexcluded entries on that line are as new, or
2. the author's slice is full of servable posts as new, or
3. the reply is full of posts as new. -/
theorem omission_explained {E : Env} {w : World} (hw : Reach E w) (hr : w.store.ready) {l : Limits} {now : Int}
    {q : Request} (h0 : 0 ∉ q.following) {r₁ r₂ : Nat}
    (h₁ : (q.users l).length ≤ r₁) (h₂ : (q.users l).length ≤ r₂) {out : List Post}
    (h : Replies l w.store now E.ret q r₁ r₂ out) {p : Post}
    (hp : Paced E w.offered p.author) (hs : Servable l w.store now E.ret q p)
    (hu : p.author ∈ q.users l) (ho : (q.lineFor p).owes p) (hout : p ∉ out) :
    l.scan ≤ ((line w.store (q.lineFor p) p.author).filter fun t =>
      decide (p.created ≤ t.created ∧ t.id ≠ p.id ∧ t.id ∉ q.excluded.take l.input)).length ∨
    ((slice l w.store now E.ret q (q.lineFor p) p.author).length = q.perLine l (q.lineFor p) ∧
      ∀ x ∈ slice l w.store now E.ret q (q.lineFor p) p.author,
        p.created ≤ x.created ∧ x ≠ p ∧ x.author = p.author ∧ Servable l w.store now E.ret q x) ∨
    (out.length = q.size l ∧ ∀ x ∈ out, p.created ≤ x.created) := by
  have b := reach_base hw
  have ha : p.author ≠ 0 := fun e => h0 (e ▸ hs.followed)
  have x := reach_exact hw ha hp
  by_cases hin : p ∈ slice l w.store now E.ret q (q.lineFor p) p.author
  · -- it reached the pool, so only the final cut can drop it
    right; right
    have hpool := slice_pool (y := p) h₁ h₂ hu hin
    obtain ⟨rest, hperm, hbeat⟩ := h.split
    have hr : p ∈ rest := (List.mem_append.1 (hperm.mem_iff.2 hpool)).resolve_left hout
    have := hperm.length_eq
    have hl := h.length
    have := List.length_pos_of_mem hr
    rw [List.length_append] at *
    exact ⟨by omega, fun y hy => hbeat y hy p hr⟩
  generalize hL : q.lineFor p = L at *
  have hm : tiny p ∈ line w.store L p.author := x.listed p hs.stored rfl L ho
  have hsort := b.sorted hr L p.author ha
  have horig : ∀ t ∈ line w.store L p.author, (E.post t.id).created = t.created :=
    fun t ht => (b.origin' ha ht).2.2.1
  have ep : E.post p.id = p := (b.offered p (b.posts _ _ hs.stored).2).1
  let r := q.read l now E.ret
  let seen := ((line w.store L p.author).reverse.takeWhile fun t =>
    decide (r.now - r.ret ≤ t.created)).filter fun t => !r.excluded.contains t.id
  have hsub : seen.Sublist (line w.store L p.author).reverse :=
    List.filter_sublist.trans (List.takeWhile_sublist _)
  have hpw : seen.Pairwise fun a b => b.created ≤ a.created :=
    (List.pairwise_reverse.2 hsort).sublist hsub
  have hseen : tiny p ∈ seen := by
    refine List.mem_filter.2 ⟨?_, by simpa [r, Request.read, tiny] using hs.unseen⟩
    rw [takeWhile_fresh hsort]
    exact List.mem_filter.2 ⟨List.mem_reverse.2 hm, by simpa [tiny, r, Request.read] using hs.fresh⟩
  by_cases htake : tiny p ∈ seen.take l.scan
  case neg =>
    -- the scan budget ran out first
    left
    obtain ⟨h1, h2⟩ := take_missing hpw hseen htake
    rw [← h1, ← List.length_reverse (as := List.filter _ (line w.store L p.author)),
      ← List.filter_reverse]
    have all : (seen.take l.scan).filter (fun t =>
        decide (p.created ≤ t.created ∧ t.id ≠ p.id ∧ t.id ∉ q.excluded.take l.input)) =
        seen.take l.scan := List.filter_eq_self.2 ?_
    · rw [← all]
      exact (((List.take_sublist ..).trans hsub).filter _).length_le
    · intro t ht
      have ht' := List.mem_of_mem_take ht
      have htl := List.mem_reverse.1 (hsub.mem ht')
      simp only [decide_eq_true_eq]
      refine ⟨h2 t ht, fun e => htake ?_, ?_⟩
      · have := horig t htl
        rw [e, ep] at this
        have : t = tiny p := by cases t; simp_all [tiny]
        exact this ▸ ht
      · simpa [r, Request.read] using (List.mem_filter.1 ht').2
  case pos =>
    -- the scan saw it, so the per-author limit dropped it
    right; left
    let ok : Post → Bool := fun p => !selfRepost r.viewer p &&
      ((q.rule l L).isEmpty || replyOk w.store.posts (q.rule l L) p)
    let kept := ((seen.take l.scan).filterMap fun t => w.store.posts t.id).filter ok
    have hslice : slice l w.store now E.ret q L p.author = kept.take (q.perLine l L) := rfl
    have hkeep : p ∈ kept := by
      refine List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨tiny p, htake, hs.stored⟩, ?_⟩
      have h1 := hs.others
      have h2 := hs.kind
      simp only [ok, r, Request.read, h1, Bool.not_false, Bool.true_and, Bool.or_eq_true]
      subst hL
      unfold Request.lineFor
      by_cases hv : q.video
      · simp [hv, Request.rule]
      · by_cases hi : isOriginal p
        · simp [hv, hi, Request.rule]
        · right
          rw [ite_eq_right hv] at h2
          simpa [hv, hi, Request.rule] using h2 (by simpa using hi)
    have hkpw : kept.Pairwise fun a b => b.created ≤ a.created := by
      refine List.Pairwise.sublist List.filter_sublist ?_
      have : (seen.take l.scan).Pairwise fun a b =>
          (E.post b.id).created ≤ (E.post a.id).created := by
        refine (hpw.sublist (List.take_sublist ..)).imp_of_mem fun {a c} h1 h2 h3 => ?_
        rw [horig a (List.mem_reverse.1 (hsub.mem (List.mem_of_mem_take h1))),
          horig c (List.mem_reverse.1 (hsub.mem (List.mem_of_mem_take h2)))]
        exact h3
      have back : ∀ i y, w.store.posts i = some y → E.post i = y := fun i y hy => by
        obtain ⟨e, ho⟩ := b.posts i y hy; rw [← e]; exact (b.offered y ho).1
      refine this.filterMap _ fun a c h1 y hy z hz => ?_
      rw [back _ _ hy, back _ _ hz] at h1; exact h1
    rw [hslice] at hin ⊢
    obtain ⟨h1, h2⟩ := take_missing hkpw hkeep hin
    refine ⟨h1, fun y hy => ⟨h2 y hy, fun e => hin (e ▸ hy), ?_, ?_⟩⟩
    · exact (scan_servable (L := L) b ha (hslice ▸ hy)).2.1
    · subst hL
      exact pool_servable b h0 (slice_pool (y := p) h₁ h₂ hu (hslice ▸ hy))

/-- **The newest posts, when limits do not bind.** Suppose startup is done, nothing times out, and
every followed author is within pace and has at most `scan` and at most the per-author limit of
entries on each line. Then a feed reply has no repeats, holds only servable posts, and any other
post that was accepted, never deleted and is servable is no newer than anything returned, and is
missing only because the reply is full. -/
theorem reply_newest {E : Env} {w : World} (hw : Reach E w) (hr : w.store.ready) {l : Limits}
    {now : Int} {q : Request} (hq : q.video = false) (h0 : 0 ∉ q.following)
    {r₁ r₂ : Nat} (h₁ : (q.users l).length ≤ r₁) (h₂ : (q.users l).length ≤ r₂)
    {out : List Post} (h : Replies l w.store now E.ret q r₁ r₂ out)
    (hp : ∀ a ∈ q.users l, Paced E w.offered a)
    (hl : ∀ a ∈ q.users l, ∀ L, (line w.store L a).length ≤ min l.scan (q.perLine l L)) :
    (out.map Post.id).Nodup ∧ out.Pairwise (fun a b => b.created ≤ a.created) ∧
    (∀ p ∈ out, Servable l w.store now E.ret q p) ∧
    ∀ p ∈ w.offered, p.id ∉ w.dead → p.author ∈ q.users l → w.clock ≤ now →
      now - E.ret ≤ p.created → p.id ∉ q.excluded.take l.input →
      selfRepost q.viewer p = false →
      (isOriginal p = false → replyOk w.store.posts (q.users l) p) → p ∉ out →
      out.length = q.size l ∧ ∀ x ∈ out, p.created ≤ x.created := by
  obtain ⟨-, s2, s3⟩ := reply_sound hw h0 h
  refine ⟨reply_nodup hw h0 hp h, s2, fun p hp => (s3 p hp).1, ?_⟩
  intro p hoff hd hu hc hf hx hself hrule hout
  have b := reach_base hw
  have hf' := mem_users hu
  have ha : p.author ≠ 0 := fun e => h0 (e ▸ hf'.1)
  have x := reach_exact hw ha (hp _ hu)
  have hst : w.store.posts p.id = some p := by
    rcases x.kept p hoff rfl with h | h | h
    · exact h
    · exact absurd h hd
    · omega
  have hs : Servable l w.store now E.ret q p :=
    ⟨hst, hf'.1, hf'.2, hf, hx, hself, by simpa [hq] using hrule⟩
  have ho : (q.lineFor p).owes p := by
    by_cases hi : isOriginal p <;> simp [Request.lineFor, hq, hi, Line.owes]
  have hm := x.listed p hst rfl _ ho
  have hlen := hl _ hu (q.lineFor p)
  have ids := x.nodup (q.lineFor p)
  rcases omission_explained hw hr h0 h₁ h₂ h (hp _ hu) hs hu ho hout with c | ⟨c1, c2⟩ | c
  · -- the count excludes `p`, so it is below the line's length
    exfalso
    have : ((line w.store (q.lineFor p) p.author).filter fun t => decide (p.created ≤ t.created ∧
        t.id ≠ p.id ∧ t.id ∉ q.excluded.take l.input)).length <
        (line w.store (q.lineFor p) p.author).length := by
      refine Nat.lt_of_le_of_ne (List.length_filter_le ..) fun e => ?_
      have := List.length_filter_eq_length_iff.1 e _ hm
      simp [tiny] at this
    omega
  · -- a full slice would need every entry of the line, including `p`
    exfalso
    let c := slice l w.store now E.ret q (q.lineFor p) p.author
    have sub : ∀ i ∈ p.id :: c.map Post.id,
        i ∈ (line w.store (q.lineFor p) p.author).map Tiny.id := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact List.mem_map_of_mem (f := Tiny.id) hm
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
        obtain ⟨⟨t, ht, e, -⟩, -⟩ := scanUser_mem hy
        rw [(b.posts _ _ e).1]; exact List.mem_map_of_mem ht
    have nd : (p.id :: c.map Post.id).Nodup := by
      refine List.nodup_cons.2 ⟨fun hi => ?_, scan_nodup b ids⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hi
      have := (c2 y hy).2.2.2.stored
      rw [e, hst] at this
      exact (c2 y hy).2.1 (Option.some.inj this).symm
    have := nd.length_le_of_subset sub
    simp only [List.length_cons, List.length_map] at this
    have : c.length = q.perLine l (q.lineFor p) := c1
    omega
  · exact c

/-! ## What goes wrong past the limits, at any cap

`Paced` and the scan budget cannot be dropped. Each theorem below builds a reachable store at the
published constants (or any cap) and shows the effect. The histories are inserts and deletes that
`Reach` allows, after startup. -/

theorem insertByTime_last {tl : List Tiny} {t : Tiny} (h : ∀ q ∈ tl, q.created ≤ t.created) :
    insertByTime tl t = tl ++ [t] := by
  have : tl.reverse.dropWhile (fun q => decide (t.created < q.created)) = tl.reverse := by
    cases hr : tl.reverse with
    | nil => rfl
    | cons a l =>
      have := h a (List.mem_reverse.1 (hr ▸ List.mem_cons_self ..))
      rw [List.dropWhile_cons_of_neg]; simp; omega
  simp [insertByTime, this]

/-- Posts of one shape by one author, for filling a line. -/
structure Uniform (u : Nat) (orig vid : Bool) (s : Store) (ps : List Post) : Prop where
  each : ∀ p ∈ ps, p.author = u ∧ s.deleted p.id = false ∧ s.posts p.id = none ∧
    isOriginal p = orig ∧ ∀ posts, videoEligible posts p = vid
  nodup : (ps.map Post.id).Nodup
  order : ps.Pairwise fun a b => a.created ≤ b.created

def mainLine (orig : Bool) : Line := if orig then .originals else .secondary

theorem main_takes {posts : Nat → Option Post} {p : Post} {o : Bool} (h : isOriginal p = o) :
    (mainLine o).takes posts p := by cases o <;> simp [mainLine, Line.takes, h]

/-- In-order arrivals with room are appended to the lines they belong to. -/
theorem fill {cap u : Nat} {orig vid : Bool} : ∀ (ps : List Post) (s : Store), s.ready →
    Uniform u orig vid s ps →
    (∀ t ∈ line s (mainLine orig) u, ∀ p ∈ ps, t.created ≤ p.created) →
    (vid → ∀ t ∈ s.videos u, ∀ p ∈ ps, t.created ≤ p.created) →
    (line s (mainLine orig) u).length + ps.length ≤ cap →
    (vid → (s.videos u).length + ps.length ≤ cap) →
    (ps.foldl (insertOne cap) s).ready ∧ (ps.foldl (insertOne cap) s).deleted = s.deleted ∧
    (∀ i, i ∉ ps.map Post.id → (ps.foldl (insertOne cap) s).posts i = s.posts i) ∧
    (∀ p ∈ ps, (ps.foldl (insertOne cap) s).posts p.id = some p) ∧
    line (ps.foldl (insertOne cap) s) (mainLine orig) u =
      line s (mainLine orig) u ++ ps.map tiny ∧
    line (ps.foldl (insertOne cap) s) (mainLine !orig) u = line s (mainLine !orig) u ∧
    (ps.foldl (insertOne cap) s).videos u =
      if vid then s.videos u ++ ps.map tiny else s.videos u
  | [], s, hr, _, _, _, _, _ => by simp [hr]
  | p :: ps, s, hr, hu, hm, hv, lm, lv => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hu.each p (by simp)
    subst a1
    have nd := List.nodup_cons.1 hu.nodup
    have od := List.pairwise_cons.1 hu.order
    simp only [List.length_cons] at lm lv
    obtain ⟨ev, h1, h2, h3, h4, h5⟩ := insertOne_new (cap := cap) a2 a3
    have app : ∀ tl : List Tiny, tl.length < cap → (∀ t ∈ tl, t.created ≤ p.created) →
        push cap s.ready tl (tiny p) = (tl ++ [tiny p], []) := by
      intro tl hl ho
      have := push_room (ready := s.ready) hl (tiny p)
      rw [hr] at this ⊢
      exact Prod.ext (by rw [this.2, ite_eq_left rfl, insertByTime_last ho]) this.1
    have pm := app (line s (mainLine orig) p.author) (Nat.lt_of_lt_of_le (by omega) lm)
      fun t ht => hm t ht p (by simp)
    have em : line (insertOne cap s p) (mainLine orig) p.author =
        line s (mainLine orig) p.author ++ [tiny p] := by
      rw [h4, ite_eq_left ⟨rfl, main_takes a4⟩, pm]
    have eo : line (insertOne cap s p) (mainLine !orig) p.author =
        line s (mainLine !orig) p.author := by
      rw [h4, ite_eq_right]
      rintro ⟨-, h⟩; cases orig <;> simp [mainLine, Line.takes, a4] at h
    have ev' : (insertOne cap s p).videos p.author =
        if vid then s.videos p.author ++ [tiny p] else s.videos p.author := by
      have e := h4 .videos p.author
      simp only [line, Line.takes, a5, true_and] at e
      rw [e]
      split
      · rename_i h; rw [app (s.videos p.author) (by have := lv h; omega) fun t ht => hv h t ht p (by simp)]
      · rfl
    have hev : ev = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
      obtain ⟨L, hL, hi⟩ := (h5 i).1 hi
      cases L with
      | originals =>
        have : orig = true := a4.symm.trans hL
        subst this; simp only [mainLine, ite_true] at pm; rw [pm] at hi; simp at hi
      | secondary =>
        have : orig = false := by simpa [Line.takes, a4] using hL
        subst this; simp only [mainLine, Bool.false_eq_true, ite_false] at pm
        rw [pm] at hi; simp at hi
      | videos =>
        have hvid : vid = true := by simpa [Line.takes, a5] using hL
        simp only [line] at hi
        rw [app (s.videos p.author) (by have := lv hvid; omega) fun t ht => hv hvid t ht p (by simp)] at hi
        simp at hi
    subst hev
    have old : ∀ i, i ≠ p.id → (insertOne cap s p).posts i = s.posts i := fun i hi => by
      rw [h3]; simp [put_other, hi]
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill (cap := cap) ps (insertOne cap s p) (by rw [h2]; exact hr)
      ⟨fun q hq => by
        obtain ⟨c1, c2, c3, c4, c5⟩ := hu.each q (by simp [hq])
        have : q.id ≠ p.id := fun e => nd.1 (e ▸ List.mem_map_of_mem hq)
        exact ⟨c1, by rw [h1]; exact c2, by rw [old _ this]; exact c3, c4, c5⟩, nd.2, od.2⟩
      (fun t ht q hq => by
        rw [em] at ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hm t ht q (by simp [hq])
        · rw [List.mem_singleton] at ht; subst ht; exact od.1 q hq)
      (fun h t ht q hq => by
        rw [ev', ite_eq_left h] at ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hv h t ht q (by simp [hq])
        · rw [List.mem_singleton] at ht; subst ht; exact od.1 q hq)
      (by rw [em]; simp; omega)
      (fun h => by rw [ev', ite_eq_left h]; have := lv h; simp; omega)
    rw [List.foldl_cons]
    refine ⟨b1, b2.trans h1, fun i hi => ?_, fun q hq => ?_, ?_, b6.trans eo, ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [b3 i hi.2, old i hi.1]
    · rcases List.mem_cons.1 hq with rfl | hq
      · rw [b3 _ nd.1, h3]; simp [put_same]
      · exact b4 q hq
    · rw [b5, em]; simp
    · rw [b7, ev']; split <;> simp

/-- One more video on a full video line deletes the oldest video's payload. The line itself is the
only thing that was full: the author's other lines still list the post. -/
theorem full_video_line_evicts {cap u : Nat} {s : Store} {p : Post} {t : Tiny} {rest : List Tiny}
    (hr : s.ready) (hd : s.deleted p.id = false) (hn : s.posts p.id = none) (ha : p.author = u)
    (hv : ∀ posts, videoEligible posts p) (hl : s.videos u = t :: rest)
    (hc : rest.length + 1 = cap) (ho : t.created ≤ p.created) :
    (insertOne cap s p).posts t.id = none := by
  subst ha
  obtain ⟨ev, -, -, h3, -, h5⟩ := insertOne_new (cap := cap) hd hn
  rw [h3, ite_eq_left]
  refine (h5 _).2 ⟨.videos, hv _, ?_⟩
  have e : rest.length + 1 + 1 - cap = 1 := by omega
  have g : ¬p.created < t.created := by omega
  simp [line, hl, push, hr, tiny, e, g]

/-- Atomic inserts at one clock reading are a reachable history. -/
theorem reach_fill {E : Env} {now : Int} : ∀ (ps : List Post) {w : World}, Reach E w →
    w.clock ≤ now →
    (∀ p ∈ ps, E.post p.id = p ∧ p.author ≠ 0 ∧ now - w.swept (p.author % 5) ≤ E.gap ∧
      admissible now E.ret p) → ∃ w', Reach E w' ∧
      w'.store = ps.foldl (insertOne E.cap) w.store ∧ w'.clock ≤ now ∧ w'.swept = w.swept ∧
      w'.dead = w.dead ∧ ∀ p, p ∈ w'.offered ↔ p ∈ ps ∨ p ∈ w.offered
  | [], w, h, hc, _ => ⟨w, h, rfl, hc, rfl, rfl, by simp⟩
  | p :: ps, w, h, hc, hp => by
    obtain ⟨a1, a2, a3, a4⟩ := hp p (by simp)
    have e : w.insert E now p =
        ⟨insertOne E.cap w.store p, now, w.swept, p :: w.offered, w.dead⟩ := by
      simp [World.insert, a4]
    obtain ⟨w', b1, b2, b3, b4, b5, b6⟩ := reach_fill ps (h.insert now p hc a1 a2 a3)
      (by rw [e]; exact Int.le_refl _) (fun q hq => by rw [e]; exact hp q (by simp [hq]))
    rw [e] at b2 b4 b5 b6
    refine ⟨w', b1, b2, b3, b4, b5, fun q => ?_⟩
    rw [b6]; simp only [List.mem_cons]; constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]

/-- A started, empty store. -/
theorem reach_ready (E : Env) :
    Reach E ⟨{}, E.start, fun _ => E.start, [], []⟩ :=
  (Reach.boot (E := E)).start {} ⟨rfl, rfl, rfl, fun L _ => by cases L <;> simp [line, Sorted]⟩

theorem admissible_of {now ret : Int} {p : Post} (h1 : p.created ≤ now + 5)
    (h2 : now - p.created ≤ ret) : admissible now ret p := decide_eq_true ⟨h1, h2⟩

namespace Overflow
/-- Author 7 posts one original video, then `cap` video reposts, one a second. -/
def x : Post := { id := 1, author := 7, created := 1, hasVideo := true }
def r (i : Nat) : Post := { id := i, author := 7, created := i, isRetweet := true, hasVideo := true }
def env (cap : Nat) (ret : Int) : Env :=
  { post := fun i => if i = 1 then x else r i, cap, ret, gap := 600, start := cap + 1 }
end Overflow

theorem range_map_nodup {n k : Nat} {f : Nat → Post} (h : ∀ i, (f i).id = i) :
    (((List.range n).map fun i => f (i + k)).map Post.id).Nodup := by
  rw [List.map_map]
  refine List.pairwise_map.2 (List.nodup_range.imp ?_)
  intro a b hab; simp only [Function.comp, h]; omega

theorem range_map_order {n k : Nat} {f : Nat → Post} (h : ∀ i, (f i).created = i) :
    ((List.range n).map fun i => f (i + k)).Pairwise fun a b => a.created ≤ b.created := by
  refine List.pairwise_map.2 (List.pairwise_lt_range.imp ?_)
  intro a b hab; rw [h, h]; omega

/-- **Video overflow hides an original, at every cap.** `cap + 1` posts by one author are enough.
The original was accepted, never deleted, is unexpired and is the only entry on the author's
original line, yet its payload is gone and no reply of either kind can hold it. -/
theorem video_overflow_hides {cap : Nat} (hc : 0 < cap) {ret : Int} (hret : (cap : Int) ≤ ret) :
    ∃ w, Reach (Overflow.env cap ret) w ∧ w.store.ready ∧ w.clock ≤ cap + 1 ∧
      Overflow.x ∈ w.offered ∧ Overflow.x.id ∉ w.dead ∧ (cap : Int) + 1 - ret ≤ 1 ∧
      w.store.originals 7 = [tiny Overflow.x] ∧
      ∀ (l : Limits) (now : Int) (q : Request) (r₁ r₂ : Nat) (out : List Post),
        0 ∉ q.following → Replies l w.store now ret q r₁ r₂ out → Overflow.x ∉ out := by
  open Overflow in
  obtain ⟨n, rfl⟩ : ∃ n, cap = n + 1 := ⟨cap - 1, by omega⟩
  let ps := (List.range n).map fun i => r (i + 2)
  have hps : ∀ p ∈ ps, ∃ i, i < n ∧ p = r (i + 2) := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact ⟨i, List.mem_range.1 hi, rfl⟩
  have adm : ∀ i, i ≤ n → admissible ((n + 1 : Nat) + 1) ret (r (i + 2)) := by
    intro i hi; exact admissible_of (by simp only [r]; omega) (by simp only [r]; omega)
  obtain ⟨w, a1, a2, a3, -, a5, a6⟩ := reach_fill (E := env (n + 1) ret) (now := (n + 1 : Nat) + 1)
    (x :: ps ++ [r (n + 2)]) (reach_ready _) (Int.le_refl _) (by
      intro p hp
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | hp | rfl
      · exact ⟨rfl, by decide, by simp [env],
          admissible_of (by simp only [x]; omega) (by simp only [x, env]; omega)⟩
      · obtain ⟨i, hi, rfl⟩ := hps p hp
        exact ⟨by simp [env, r], by simp [r], by simp [env], adm i (by omega)⟩
      · exact ⟨by simp [env, r], by simp [r], by simp [env], adm n (by omega)⟩)
  have vid : ∀ i posts, videoEligible posts (r i) = true := by intro i posts; simp [videoEligible, r]
  -- the original
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill (cap := n + 1) (u := 7) (orig := true) (vid := true)
    [x] {} rfl ⟨by simp [x, isOriginal, videoEligible], by simp, by simp⟩ (by simp [mainLine, line])
    (by simp) (by simp [mainLine, line]) (by simp)
  have store : w.store = insertOne (n + 1) (ps.foldl (insertOne (n + 1))
      ([x].foldl (insertOne (n + 1)) {})) (r (n + 2)) := by
    rw [a2, List.foldl_append]; rfl
  generalize [x].foldl (insertOne (n + 1)) {} = s1 at *
  -- reposts up to a full video line
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := fill (cap := n + 1) (u := 7) (orig := false)
    (vid := true) ps s1 b1
    ⟨fun p hp => by
      obtain ⟨i, hi, rfl⟩ := hps p hp
      exact ⟨rfl, by rw [b2], by rw [b3 _ (by simp [x, r])], by simp [r, isOriginal], vid _⟩,
      range_map_nodup fun _ => rfl, range_map_order fun _ => rfl⟩
    (by
      have : line s1 (mainLine false) 7 = [] := b6
      simp [this])
    (by
      intro _ t ht p hp
      obtain ⟨i, hi, rfl⟩ := hps p hp
      rw [b7] at ht; simp at ht; subst ht; simp [tiny, x, r]; omega)
    (by
      have : line s1 (mainLine false) 7 = [] := b6
      simp [this, ps])
    (by intro _; rw [b7]; simp [ps]; omega)
  have fresh : (ps.foldl (insertOne (n + 1)) s1).posts (r (n + 2)).id = none := by
    rw [c3 _ (by
      intro h; obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := hps p hp
      simp only [r] at e; omega), b3 _ (by simp [x, r])]
  have gone : w.store.posts x.id = none := by
    rw [store]
    exact full_video_line_evicts (u := 7) (t := tiny x) (rest := ps.map tiny) c1
      (by rw [c2, b2]) fresh rfl (vid _) (by rw [c7, b7]; simp) (by simp [ps])
      (by simp [tiny, x, r]; omega)
  refine ⟨w, a1, ?_, by simpa using a3, (a6 x).2 (by simp), by rw [a5]; simp, by omega, ?_, ?_⟩
  · rw [store, (insertOne_flags ..).2]; exact c1
  · obtain ⟨ev, -, -, -, h4, -⟩ := insertOne_new (cap := n + 1) (p := r (n + 2)) (by rw [c2, b2]) fresh
    have e := h4 .originals 7
    rw [ite_eq_right (by simp [Line.takes, r, isOriginal])] at e
    have e6 : line _ .originals 7 = line _ .originals 7 := c6
    have e5 : line _ .originals 7 = line _ .originals 7 ++ _ := b5
    rw [store]
    exact e.trans (e6.trans (e5.trans rfl))
  · intro l now q r₁ r₂ out h0 h hx
    have := ((reply_sound a1 h0 h).2.2 _ hx).1.stored
    rw [gone] at this; simp at this

theorem takeWhile_all {α : Type} {f : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a) →
    l.takeWhile f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons_of_pos (h a (by simp)), takeWhile_all fun b hb => h b (by simp [hb])]

theorem users_single {l : Limits} (h : 0 < l.input) :
    Request.users l { viewer := 9, following := [7] } = [7] := by
  obtain ⟨m, hm⟩ : ∃ m, l.input = m + 1 := ⟨l.input - 1, by omega⟩
  have : dedupBy id [] [7] = [7] := by decide
  simp [Request.users, requestUsers, hm, this, blocked]

namespace Redelivery
/-- Author 8 posts a video. Author 7 reposts it, then posts `cap` original videos. -/
def src : Post := { id := 1, author := 8, created := 1, hasVideo := true }
def x : Post := { id := 2, author := 7, created := 2, isRetweet := true, source := some 1 }
def v (i : Nat) : Post := { id := i, author := 7, created := i, hasVideo := true }
def env (cap : Nat) (ret : Int) : Env :=
  { post := fun i => if i = 1 then src else if i = 2 then x else v i, cap, ret, gap := 600,
    start := cap + 2 }
end Redelivery

/-- **A redelivered repost is served twice, at every cap.** The video overflow removes the repost's
payload but not its secondary entry. Once its source is deleted the repost no longer counts as
video, so redelivery restores the payload and lists it again. Every feed reply that asks for
author 7 at published limits, with no timeout, then repeats it. -/
theorem redelivery_repeats {cap : Nat} (hc : 2 ≤ cap) {ret : Int} (hret : (cap : Int) + 1 ≤ ret) :
    ∃ w, Reach (Redelivery.env cap ret) w ∧ w.store.ready ∧ w.clock ≤ cap + 2 ∧
      w.store.secondary 7 = [tiny Redelivery.x, tiny Redelivery.x] ∧
      ∀ out, Replies { cap } w.store (cap + 2) ret { viewer := 9, following := [7] } 1 1 out →
        ¬(out.map Post.id).Nodup := by
  open Redelivery in
  obtain ⟨n, rfl⟩ : ∃ n, cap = n + 1 := ⟨cap - 1, by omega⟩
  let ps := (List.range n).map fun i => v (i + 3)
  have hps : ∀ p ∈ ps, ∃ i, i < n ∧ p = v (i + 3) := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact ⟨i, List.mem_range.1 hi, rfl⟩
  have adm : ∀ i, i ≤ n → admissible ((n + 1 : Nat) + 2) ret (v (i + 3)) := by
    intro i hi; exact admissible_of (by simp only [v]; omega) (by simp only [v]; omega)
  have admx : admissible ((n + 1 : Nat) + 2) ret x :=
    admissible_of (by simp only [x]; omega) (by simp only [x]; omega)
  obtain ⟨w, a1, a2, a3, a4, -, -⟩ := reach_fill (E := env (n + 1) ret) (now := (n + 1 : Nat) + 2)
    (src :: x :: ps ++ [v (n + 3)]) (reach_ready _) (Int.le_refl _) (by
      intro p hp
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | hp | rfl
      · exact ⟨rfl, by decide, by simp [env],
          admissible_of (by simp only [src]; omega) (by simp only [src, env]; omega)⟩
      · exact ⟨rfl, by decide, by simp [env], admx⟩
      · obtain ⟨i, hi, rfl⟩ := hps p hp
        exact ⟨by simp [env, v], by simp [v], by simp [env], adm i (by omega)⟩
      · exact ⟨by simp [env, v], by simp [v], by simp [env], adm n (by omega)⟩)
  have vid : ∀ i posts, videoEligible posts (v i) = true := by intro i posts; simp [videoEligible, v]
  -- the source and its repost
  let s0 := [src, x].foldl (insertOne (n + 1)) {}
  have store : w.store = insertOne (n + 1) (ps.foldl (insertOne (n + 1)) s0) (v (n + 3)) := by
    rw [a2, List.foldl_append]; rfl
  have k0 : s0.ready = true ∧ s0.deleted = (fun _ => false) ∧
      (∀ i, i ≠ 1 → i ≠ 2 → s0.posts i = none) ∧ s0.originals 7 = [] ∧
      s0.secondary 7 = [tiny x] ∧ s0.videos 7 = [tiny x] := by
    have e : n + 1 - 1 = n := rfl
    have hn : 1 ≤ n := by omega
    refine ⟨?_, ?_, fun i h1 h2 => ?_, ?_, ?_, ?_⟩ <;>
      simp [s0, insertOne, src, x, push, put, videoEligible, isOriginal, insertByTime, tiny, *]
  generalize s0 = s1 at *
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k0
  -- original videos up to a full video line
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := fill (cap := n + 1) (u := 7) (orig := true)
    (vid := true) ps s1 k1
    ⟨fun p hp => by
      obtain ⟨i, hi, rfl⟩ := hps p hp
      exact ⟨rfl, by rw [k2], k3 _ (by simp [v]) (by simp [v]), by simp [v, isOriginal], vid _⟩,
      range_map_nodup fun _ => rfl, range_map_order fun _ => rfl⟩
    (by simp [mainLine, line, k4])
    (by
      intro _ t ht p hp
      obtain ⟨i, hi, rfl⟩ := hps p hp
      rw [k6, List.mem_singleton] at ht; subst ht; simp only [tiny, x, v]; omega)
    (by simp [mainLine, line, k4, ps]) (by intro _; rw [k6]; simp [ps]; omega)
  simp only [ite_true, k6] at c7
  have c6 : (ps.foldl (insertOne (n + 1)) s1).secondary 7 = [tiny x] := c6.trans k5
  generalize hs2 : ps.foldl (insertOne (n + 1)) s1 = s2 at *
  have fresh : s2.posts (v (n + 3)).id = none := by
    rw [c3 _ (by
      intro h; obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := hps p hp
      simp only [v] at e; omega), k3 _ (by simp [v]) (by simp [v])]
  have hd2 : s2.deleted (v (n + 3)).id = false := by rw [c2, k2]
  -- one more video evicts the repost's payload
  have gone : w.store.posts 2 = none := by
    rw [store]
    exact full_video_line_evicts (u := 7) (t := tiny x) (rest := ps.map tiny) c1 hd2 fresh rfl
      (vid _) (by rw [c7]; rfl) (by simp [ps]) (by simp only [tiny, x, v]; omega)
  have hsec : w.store.secondary 7 = [tiny x] := by
    obtain ⟨ev, -, -, -, h4, -⟩ := insertOne_new (cap := n + 1) hd2 fresh
    have e := h4 .secondary 7
    rw [ite_eq_right (by simp [Line.takes, v, isOriginal])] at e
    rw [store]; exact e.trans c6
  have hdel : w.store.deleted = fun _ => false := by rw [store, (insertOne_flags ..).1, c2, k2]
  have hready : w.store.ready := by rw [store, (insertOne_flags ..).2]; exact c1
  -- the source is deleted, then the repost arrives again
  have a5 := a1.delete 1 (n + 3) (by show (1 : Int) ≤ n + 3; omega)
  have a6 := a5.insert ((n + 1 : Nat) + 2) x (by simpa using a3) rfl (by decide)
    (by simp only [a4]; simp [env])
  let s4 := markDeleted w.store 1 (n + 3)
  have hs4 : s4.deleted x.id = false ∧ s4.posts x.id = none ∧ s4.secondary 7 = [tiny x] ∧
      s4.ready = true ∧ s4.posts 1 = none := by
    refine ⟨?_, ?_, hsec, hready, ?_⟩
    · simp [s4, markDeleted, put, x, hdel]
    · simp only [s4, markDeleted]; rw [put_other _ _ (by simp [x])]; exact gone
    · simp [s4, markDeleted, put]
  obtain ⟨d1, d2, d3, d4, d5⟩ := hs4
  obtain ⟨ev, -, e2, e3, e4, e5⟩ := insertOne_new (cap := n + 1) d1 d2
  have novid : videoEligible (put s4.posts x.id (some x)) x = false := by
    have : put s4.posts x.id (some x) 1 = none := by rw [put_other _ _ (by simp [x])]; exact d5
    simp only [videoEligible, show x.source = some 1 from rfl, Option.bind_some, this]; rfl
  have room := push_room (cap := n + 1) (ready := true) (tl := [tiny x]) (by simp; omega) (tiny x)
  have hline : (insertOne (n + 1) s4 x).secondary 7 = [tiny x, tiny x] := by
    have e := e4 .secondary 7
    rw [ite_eq_left ⟨rfl, by simp [Line.takes, x, isOriginal]⟩] at e
    simp only [line, d3, d4] at e
    rw [e, room.2, ite_eq_left rfl, insertByTime_last (by simp)]; rfl
  have hev : ev = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
    obtain ⟨L, hL, hi⟩ := (e5 i).1 hi
    cases L with
    | originals => simp [Line.takes, x, isOriginal] at hL
    | secondary =>
      have : line s4 .secondary x.author = [tiny x] := d3
      rw [this, d4, room.1] at hi; simp at hi
    | videos => simp only [Line.takes, novid] at hL; simp at hL
  have hpost : (insertOne (n + 1) s4 x).posts x.id = some x := by
    rw [e3, hev]; simp [put_same]
  have hw : (World.insert (env (n + 1) ret) ((n + 1 : Nat) + 2) x
      { w with store := s4, dead := 1 :: w.dead }) =
      ⟨insertOne (n + 1) s4 x, (n + 1 : Nat) + 2, w.swept, x :: w.offered, 1 :: w.dead⟩ :=
    ite_eq_left admx
  refine ⟨_, a6, ?_, ?_, ?_, ?_⟩
  · rw [hw]; exact e2.trans d4
  · rw [hw]; exact Int.le_refl _
  · rw [hw]; exact hline
  · rw [hw]; dsimp only
    intro out h hnd
    have users : Request.users { cap := n + 1 } { viewer := 9, following := [7] } = [7] :=
      users_single (show 0 < 10000 by decide)
    have sec : scanUser (insertOne (n + 1) s4 x).posts
        (Request.read { cap := n + 1 } { viewer := 9, following := [7] } ((n + 1 : Nat) + 2) ret)
        500 30 [7] [tiny x, tiny x] = [x, x] := by
      have hf : ((n + 1 : Nat) : Int) + 2 - ret ≤ 2 := by omega
      have hp' : (insertOne (n + 1) s4 x).posts 2 = some x := hpost
      simp only [scanUser, Request.read, tiny, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.takeWhile_cons, show x.created = 2 from rfl, hf, decide_true,
        ite_true, List.takeWhile_nil, List.take_nil, List.contains_nil, Bool.not_false,
        List.filter_cons, List.filter_nil, List.take_succ_cons, List.filterMap_cons,
        show x.id = 2 from rfl, hp', List.filterMap_nil]
      rfl
    have hpool : ∃ front, front.length ≤ 50 ∧ pool { cap := n + 1 } (insertOne (n + 1) s4 x)
        ((n + 1 : Nat) + 2) ret { viewer := 9, following := [7] } 1 1 = front ++ [x, x] := by
      refine ⟨scanUser (insertOne (n + 1) s4 x).posts (Request.read { cap := n + 1 }
        { viewer := 9, following := [7] } ((n + 1 : Nat) + 2) ret) 500 50 []
        ((insertOne (n + 1) s4 x).originals 7), scanUser_length .., ?_⟩
      simp only [pool, Bool.false_eq_true, ite_false, allPosts, users, List.take_succ_cons,
        List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, hline]
      rw [ite_eq_left ⟨show 0 < 30 by decide, by simp⟩]
      exact congrArg _ sec
    obtain ⟨front, hf, hpool⟩ := hpool
    obtain ⟨rest, hperm, -⟩ := h.split
    have hlen := h.length
    have h2 := hperm.length_eq
    rw [hpool] at hperm hlen h2
    have : out.length = front.length + 2 := by
      rw [hlen]; simp [Request.size]; omega
    have hrest : rest = [] := by
      rw [List.length_append, List.length_append] at h2
      exact List.eq_nil_of_length_eq_zero (by simp at h2; omega)
    rw [hrest, List.append_nil] at hperm
    have := (hperm.map Post.id).nodup_iff.1 hnd
    rw [List.map_append] at this
    simpa using (List.nodup_append.1 this).2.1

namespace Starve
/-- Author 7 reposts something, then writes `n` replies to a post Thunder does not hold. -/
def x : Post := { id := 1, author := 7, created := 1, isRetweet := true, source := some 5000000 }
def y (i : Nat) : Post := { id := i, author := 7, created := i, isReply := true, replyTo := some 0 }
def env (cap n : Nat) (ret : Int) : Env :=
  { post := fun i => if i = 1 then x else y i, cap, ret, gap := 600, start := n + 1 }
end Starve

/-- **A scan budget of unanswerable replies hides a repost.** At published limits that is 500
replies. The author is far below the 5,000 cap and holds one servable repost, yet a feed reply for
that author is missing it. This is cause 1 of `omission_explained`. -/
theorem scan_starves {l : Limits} (hcap : l.scan + 1 ≤ l.cap) (hin : 0 < l.input) {ret : Int}
    (hret : (l.scan : Int) ≤ ret) :
    ∃ w, Reach (Starve.env l.cap l.scan ret) w ∧ w.store.ready ∧ w.clock ≤ l.scan + 1 ∧
      (w.store.secondary 7).length = l.scan + 1 ∧
      Servable l w.store (l.scan + 1) ret { viewer := 9, following := [7] } Starve.x ∧
      slice l w.store (l.scan + 1) ret { viewer := 9, following := [7] } .secondary 7 = [] ∧
      ∀ r₁ r₂ out, Replies l w.store (l.scan + 1) ret { viewer := 9, following := [7] } r₁ r₂ out →
        Starve.x ∉ out := by
  open Starve in
  let ps := (List.range l.scan).map fun i => y (i + 2)
  have hps : ∀ p ∈ ps, ∃ i, i < l.scan ∧ p = y (i + 2) := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact ⟨i, List.mem_range.1 hi, rfl⟩
  obtain ⟨w, a1, a2, a3, -, -, -⟩ := reach_fill (E := env l.cap l.scan ret) (now := l.scan + 1)
    ([x] ++ ps) (reach_ready _) (by simp [env]) (by
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with rfl | hp
      · exact ⟨rfl, by decide, by simp [env],
          admissible_of (by simp only [x]; omega) (by simp only [x, env]; omega)⟩
      · obtain ⟨i, hi, rfl⟩ := hps p hp
        exact ⟨by simp [env, y], by simp [y], by simp [env],
          admissible_of (by simp only [y]; omega) (by simp only [y, env]; omega)⟩)
  have a2 : w.store = ps.foldl (insertOne l.cap) ([x].foldl (insertOne l.cap) {}) := by
    rw [a2, List.foldl_append]; rfl
  have k0 : ∀ s, s = [x].foldl (insertOne l.cap) {} → s.ready = true ∧
      s.deleted = (fun _ => false) ∧ (∀ i, i ≠ 1 → s.posts i = none) ∧ s.posts 1 = some x ∧
      s.secondary 7 = [tiny x] ∧ s.videos 7 = [] := by
    have hc0 : ¬l.cap = 0 := by omega
    rintro s rfl
    refine ⟨?_, ?_, fun i h1 => ?_, ?_, ?_, ?_⟩ <;>
      simp [insertOne, x, push, put, videoEligible, isOriginal, insertByTime, tiny, *]
  generalize hs1 : [x].foldl (insertOne l.cap) {} = s1 at *
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k0 s1 rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := fill (cap := l.cap) (u := 7) (orig := false)
    (vid := false) ps s1 k1
    ⟨fun p hp => by
      obtain ⟨i, hi, rfl⟩ := hps p hp
      exact ⟨rfl, by rw [k2], k3 _ (by simp [y]), by simp [y, isOriginal],
        by simp [y, videoEligible]⟩,
      range_map_nodup fun _ => rfl, range_map_order fun _ => rfl⟩
    (by
      intro t ht p hp
      obtain ⟨i, hi, rfl⟩ := hps p hp
      have ht : t ∈ s1.secondary 7 := ht
      rw [k5, List.mem_singleton] at ht; subst ht; simp only [tiny, x, y]; omega)
    (by simp) (by
      show (s1.secondary 7).length + ps.length ≤ l.cap
      rw [k5]; simp [ps]; omega) (by simp)
  have c5 : (ps.foldl (insertOne l.cap) s1).secondary 7 = s1.secondary 7 ++ ps.map tiny := c5
  rw [← a2] at c1 c3 c4 c5
  have hx : w.store.posts 1 = some x := by
    rw [c3 1 (by
      intro h; obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := hps p hp
      simp [y] at e)]; exact k4
  have h0 : w.store.posts 0 = none := by
    rw [c3 0 (by
      intro h; obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := hps p hp
      simp [y] at e)]; exact k3 0 (by decide)
  have users : Request.users l { viewer := 9, following := [7] } = [7] :=
    users_single hin
  have hs : slice l w.store (l.scan + 1) ret { viewer := 9, following := [7] } .secondary 7 = [] := by
    refine scan_budget_starves _ _ _ _ _ _ (by rw [Request.rule, users]; simp) ?_
    intro t ht p hp
    -- the newest 500 entries are the replies
    have hw : line w.store .secondary 7 = tiny x :: ps.map tiny := by
      show w.store.secondary 7 = _; rw [c5, k5]; rfl
    rw [hw, List.reverse_cons] at ht
    have hsub : ((((ps.map tiny).reverse ++ [tiny x]).takeWhile fun t => decide
        ((Request.read l { viewer := 9, following := [7] } (l.scan + 1) ret).now -
          (Request.read l { viewer := 9, following := [7] } (l.scan + 1) ret).ret ≤ t.created)).filter
        fun t => !(Request.read l { viewer := 9, following := [7] } (l.scan + 1) ret).excluded.contains t.id) =
        (ps.map tiny).reverse ++ [tiny x] := by
      rw [takeWhile_all, List.filter_eq_self.2]
      · intro t _; simp [Request.read]
      · intro t ht
        refine decide_eq_true ?_
        show (l.scan : Int) + 1 - ret ≤ t.created
        rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
          obtain ⟨i, hi, rfl⟩ := hps p hp
          simp only [tiny, y]; omega
        · rw [List.mem_singleton] at ht; subst ht; simp only [tiny, x]; omega
    rw [hsub, List.take_append_of_le_length (by simp [ps])] at ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_mem_take ht))
    have := c4 z hz
    rw [show (tiny z).id = z.id from rfl, this] at hp
    obtain ⟨i, hi, rfl⟩ := hps z hz
    cases hp
    simp [replyOk, y, h0]
  refine ⟨w, a1, c1, a3, by rw [c5, k5]; simp [ps], ?_, hs, ?_⟩
  · exact ⟨hx, by simp [x], by decide, by simp only [x]; omega, by simp, by simp [selfRepost, x],
      by intro _; simp [replyOk, x]⟩
  · intro r₁ r₂ out h hm
    obtain ⟨u, hu, hp⟩ := mem_pool (h.mem hm)
    rw [users, List.mem_singleton] at hu; subst hu
    simp only [Bool.false_eq_true, ite_false] at hp
    rcases hp with hp | hp
    · have := (scan_servable (reach_base a1) (by decide) hp).2.2.1
      simp [Line.holds, isOriginal, x] at this
    · have hp : x ∈ slice l w.store (l.scan + 1) ret { viewer := 9, following := [7] } .secondary 7 := hp
      rw [hs] at hp; simp at hp

/-- What `DropDuplicatesFilter` leaves of a repeating reply is strictly shorter: the user never
sees the repeat, but it used up a place in the reply. -/
theorem repeat_costs_a_place {out : List Post} (h : ¬(out.map Post.id).Nodup) :
    ((dedupBy Post.id [] out).map Post.id).Nodup ∧ (dedupBy Post.id [] out).length < out.length := by
  have h1 := dedupBy_nodup Post.id [] out
  have h2 := dedupBy_sublist Post.id [] out
  refine ⟨h1, Nat.lt_of_le_of_ne h2.length_le fun e => h ?_⟩
  rw [h2.eq_of_length e] at h1; exact h1

/-! ## Startup (`finalize_init`) -/

/-- The last loop of `finalize_init`: remove payloads that have a tombstone. -/
def bury (s : Store) : Store := { s with posts := fun i => if s.deleted i then none else s.posts i }

theorem bury_buried (s : Store) : Buried (bury s) := by intro i hi; simp_all [bury]

/-- It changes nothing in a reachable state. -/
theorem bury_reach {E : Env} {w : World} (h : Reach E w) : bury w.store = w.store := by
  have b := reach_base h
  have : (fun i => if w.store.deleted i then none else w.store.posts i) = w.store.posts := by
    funext i; split
    · rename_i hd; exact ((b.dead i (b.tomb i hd)).1).symm
    · rfl
  simp only [bury, this]

/-- **Why that loop is needed.** During catch-up batches run at the same time. If a delete lands
between the tombstone check and the payload write of the same post, the payload survives. -/
theorem catchup_race_resurrects (s : Store) (p : Post) (t : Int) :
    let d := markDeleted s p.id t
    let r := { d with posts := put d.posts p.id (some p) }
    r.posts p.id = some p ∧ ¬Buried r ∧ (bury r).posts p.id = none := by
  refine ⟨by simp [put_same], fun h => ?_, by simp [bury, markDeleted, put_same]⟩
  have := h p.id (by simp [markDeleted, put_same])
  simp [put_same] at this

/-- A timeline whose last entry has expired yields nothing: the scan stops at once. -/
theorem stale_tail_blanks (posts : Nat → Option Post) {r : Read} (scan per : Nat) (fl : List Nat)
    (tl : List Tiny) {t : Tiny} (h : t.created < r.now - r.ret) :
    scanUser posts r scan per fl (tl ++ [t]) = [] := by
  have : ¬r.now - r.ret ≤ t.created := by omega
  simp [scanUser, this]

/-- Trimming looks only at the front, so it leaves such a tail in place while the front is fresh. -/
theorem stale_tail_stays {cap : Nat} {now ret : Int} {t : Tiny} {tl : List Tiny}
    (hl : (t :: tl).length ≤ cap) (h : now - t.created ≤ ret) :
    trim cap now ret (t :: tl) = t :: tl := by
  rw [trim, ite_eq_right]; omega

/-- **Startup race.** `finalize_init` sorts, then sets `initialized`, and does not stop the
consumers. A late post stored between the two is appended, not placed by time. Once that post
expires, none of the author's older entries on the line are returned. -/
theorem startup_race_blanks {cap : Nat} {s : Store} {p : Post} (hr : s.ready = false)
    (hd : s.deleted p.id = false) (hn : s.posts p.id = none) (ho : isOriginal p)
    (hl : (s.originals p.author).length < cap) :
    (insertOne cap s p).originals p.author = s.originals p.author ++ [tiny p] ∧
    ∀ (posts : Nat → Option Post) (r : Read) (scan per : Nat) (fl : List Nat),
      p.created < r.now - r.ret →
      scanUser posts r scan per fl ((insertOne cap s p).originals p.author) = [] := by
  obtain ⟨ev, -, -, -, h4, -⟩ := insertOne_new (cap := cap) hd hn
  have e := h4 .originals p.author
  rw [ite_eq_left ⟨rfl, ho⟩, (push_room (tl := line s .originals p.author) hl _).2, hr] at e
  have e : (insertOne cap s p).originals p.author = s.originals p.author ++ [tiny p] := by
    simpa [line] using e
  exact ⟨e, fun posts r scan per fl h => by rw [e]; exact stale_tail_blanks _ _ _ _ _ h⟩

/-! ## Interleaving

A read holds a lock on one author's timeline, then looks payloads up one at a time while writers
run. `Micro` lists the single-lock writes. After startup a semaphore of one lets a single batch
write at a time, which is what makes the premises of `put` and `tomb` hold when they run. The
trimmer takes no permit, so its writes may fall anywhere. -/

def setLine (s : Store) (L : Line) (u : Nat) (tl : List Tiny) : Store :=
  match L with
  | .originals => { s with originals := put s.originals u tl }
  | .secondary => { s with secondary := put s.secondary u tl }
  | .videos => { s with videos := put s.videos u tl }

inductive Micro (f : Facts) : Store → Store → Prop where
  /-- `posts.insert`, after `deleted_posts.contains_key` said no -/
  | put (s : Store) (p : Post) (h : f.Fits p) (hd : s.deleted p.id = false) :
      Micro f s { s with posts := put s.posts p.id (some p) }
  /-- `push_capped` under the author's lock -/
  | push (s : Store) (L : Line) (p : Post) (cap : Nat) (ready : Bool) (h : f.Fits p)
      (hL : L.holds p) : Micro f s (setLine s L p.author
        (push cap ready (line s L p.author) (tiny p)).1)
  /-- `posts.remove`, from an eviction, a delete, a trim or startup -/
  | drop (s : Store) (i : Nat) : Micro f s { s with posts := put s.posts i none }
  /-- `deleted_posts.insert`, after `posts.remove` -/
  | tomb (s : Store) (i : Nat) (h : s.posts i = none) :
      Micro f s { s with deleted := put s.deleted i true }
  /-- the deletion log -/
  | log (s : Store) (t : Tiny) : Micro f s (setLine s .originals 0 (s.originals 0 ++ [t]))
  /-- trimming, sorting or removing one timeline -/
  | relist (s : Store) (L : Line) (u : Nat) (tl : List Tiny) (h : ∀ t ∈ tl, t ∈ line s L u) :
      Micro f s (setLine s L u tl)
  /-- `deleted_posts.remove` -/
  | untomb (s : Store) (i : Nat) : Micro f s { s with deleted := put s.deleted i false }

inductive Micros (f : Facts) : Store → Store → Prop where
  | refl (s : Store) : Micros f s s
  | tail {s t u : Store} (h : Micros f s t) (m : Micro f t u) : Micros f s u

theorem setLine_consistent {f : Facts} {s : Store} (h : Consistent f s) {L : Line} {u : Nat}
    {tl : List Tiny} (hu : u ≠ 0 → ∀ t ∈ tl, f.author t.id = u ∧ f.created t.id = t.created ∧
      (L = .originals → f.original t.id = true) ∧ (L = .secondary → f.original t.id = false)) :
    Consistent f (setLine s L u tl) := by
  have get : ∀ (m : Nat → List Tiny) (v : Nat) (t : Tiny), t ∈ put m u tl v →
      (v = u ∧ t ∈ tl) ∨ t ∈ m v := by
    intro m v t ht
    by_cases e : v = u
    · subst e; rw [put_same] at ht; exact .inl ⟨rfl, ht⟩
    · rw [put_other _ _ e] at ht; exact .inr ht
  cases L with
  | originals =>
    refine ⟨h.posts, fun v hv t ht => ?_, h.secondary, h.videos⟩
    rcases get _ _ _ ht with ⟨rfl, hm⟩ | ht
    · obtain ⟨a, b, c, -⟩ := hu hv t hm; exact ⟨a, b, c rfl⟩
    · exact h.originals v hv t ht
  | secondary =>
    refine ⟨h.posts, h.originals, fun v hv t ht => ?_, h.videos⟩
    rcases get _ _ _ ht with ⟨rfl, hm⟩ | ht
    · obtain ⟨a, b, -, c⟩ := hu hv t hm; exact ⟨a, b, c rfl⟩
    · exact h.secondary v hv t ht
  | videos =>
    refine ⟨h.posts, h.originals, h.secondary, fun v hv t ht => ?_⟩
    rcases get _ _ _ ht with ⟨rfl, hm⟩ | ht
    · obtain ⟨a, b, -⟩ := hu hv t hm; exact ⟨a, b⟩
    · exact h.videos v hv t ht

theorem line_facts {f : Facts} {s : Store} (h : Consistent f s) {L : Line} {u : Nat} (hu : u ≠ 0)
    {t : Tiny} (ht : t ∈ line s L u) : f.author t.id = u ∧ f.created t.id = t.created ∧
      (L = .originals → f.original t.id = true) ∧ (L = .secondary → f.original t.id = false) := by
  cases L with
  | originals => obtain ⟨a, b, c⟩ := h.originals u hu t ht; exact ⟨a, b, by simp [c], by simp⟩
  | secondary => obtain ⟨a, b, c⟩ := h.secondary u hu t ht; exact ⟨a, b, by simp, by simp [c]⟩
  | videos => obtain ⟨a, b⟩ := h.videos u hu t ht; exact ⟨a, b, by simp, by simp⟩

theorem setLine_same (s : Store) (L : Line) (u : Nat) (tl : List Tiny) :
    (setLine s L u tl).posts = s.posts ∧ (setLine s L u tl).deleted = s.deleted := by
  cases L <;> exact ⟨rfl, rfl⟩

/-- Every single write keeps timelines and payloads truthful and deleted payloads absent. -/
theorem micro_safe {f : Facts} {s t : Store} (m : Micro f s t) (hc : Consistent f s)
    (hb : Buried s) : Consistent f t ∧ Buried t := by
  have keep : ∀ L u tl, Buried (setLine s L u tl) := by
    intro L u tl i hi; rw [(setLine_same ..).2] at hi; rw [(setLine_same ..).1]; exact hb i hi
  cases m with
  | put p h hd =>
    refine ⟨⟨fun i q hq => ?_, hc.originals, hc.secondary, hc.videos⟩, fun i hi => ?_⟩
    · by_cases e : i = p.id
      · subst e; simp only [put_same, Option.some.injEq] at hq; subst hq; exact ⟨rfl, h⟩
      · simp only [put_other _ _ e] at hq; exact hc.posts i q hq
    · by_cases e : i = p.id
      · subst e; simp [hd] at hi
      · simp only [put_other _ _ e]; exact hb i hi
  | push L p cap ready h hL =>
    refine ⟨setLine_consistent hc fun hu t ht => ?_, keep _ _ _⟩
    rcases push_mem ht with rfl | ht
    · refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> rintro rfl
      · exact h.2.2.trans hL
      · rw [show f.original (tiny p).id = isOriginal p from h.2.2]; simpa [Line.holds] using hL
    · exact line_facts hc hu ht
  | drop i =>
    refine ⟨⟨fun j q hq => ?_, hc.originals, hc.secondary, hc.videos⟩, fun j hj => ?_⟩
    · by_cases e : j = i
      · subst e; simp [put_same] at hq
      · simp only [put_other _ _ e] at hq; exact hc.posts j q hq
    · by_cases e : j = i
      · subst e; simp [put_same]
      · simp only [put_other _ _ e]; exact hb j hj
  | tomb i h =>
    refine ⟨⟨hc.posts, hc.originals, hc.secondary, hc.videos⟩, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; exact h
    · simp only [put_other _ _ e] at hj; exact hb j hj
  | log t => exact ⟨setLine_consistent hc fun h => absurd rfl h, keep _ _ _⟩
  | relist L u tl h =>
    exact ⟨setLine_consistent hc fun hu t ht => line_facts hc hu (h t ht), keep _ _ _⟩
  | untomb i =>
    refine ⟨⟨hc.posts, hc.originals, hc.secondary, hc.videos⟩, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; simp [put_same] at hj
    · simp only [put_other _ _ e] at hj; exact hb j hj

theorem micros_safe {f : Facts} {s t : Store} (m : Micros f s t) (hc : Consistent f s)
    (hb : Buried s) : Consistent f t ∧ Buried t := by
  induction m with
  | refl => exact ⟨hc, hb⟩
  | tail _ m ih => exact micro_safe m ih.1 ih.2

/-- `mark_as_deleted` is three single writes. -/
theorem delete_micros (f : Facts) (s : Store) (i : Nat) (t : Int) :
    Micros f s (markDeleted s i t) :=
  (((Micros.refl s).tail (.drop s i)).tail (.tomb _ i (by simp [put_same]))).tail (.log _ ⟨i, t⟩)

/-- One read of one line. `look` is the payload lookup and `ok` the self-repost and reply checks,
each made at its own moment. -/
def scanLive (look : Tiny → Option Post) (ok : Post → Bool) (r : Read) (scan per : Nat)
    (tl : List Tiny) : List Post :=
  ((((tl.reverse.takeWhile fun t => decide (r.now - r.ret ≤ t.created)).filter fun t =>
    !r.excluded.contains t.id).take scan).filterMap look |>.filter ok).take per

theorem scanUser_live (posts : Nat → Option Post) (r : Read) (scan per : Nat) (fl : List Nat)
    (tl : List Tiny) : scanUser posts r scan per fl tl = scanLive (fun t => posts t.id)
      (fun p => !selfRepost r.viewer p && (fl.isEmpty || replyOk posts fl p)) r scan per tl := rfl

/-- **Reads under concurrent writes.** `σ` lists the states the writers pass through. The timeline
comes from one of them and each payload from any other. Every returned post is still by the right
author, unexpired, not excluded, and was stored and not deleted at the moment it was looked up.
If the timeline has no repeats, neither has the result. The reply is not one snapshot. -/
theorem concurrent_read_sound {f : Facts} {σ : Nat → Store} (h0 : Consistent f (σ 0))
    (hb : Buried (σ 0)) (hσ : ∀ n, Micros f (σ n) (σ (n + 1))) {L : Line} {u : Nat} (hu : u ≠ 0)
    (n : Nat) (moment : Tiny → Nat) (ok : Post → Bool) (r : Read) (scan per : Nat) :
    let out := scanLive (fun t => (σ (moment t)).posts t.id) ok r scan per (line (σ n) L u)
    (∀ p ∈ out, p.author = u ∧ r.now - r.ret ≤ p.created ∧ p.id ∉ r.excluded ∧ ok p ∧
      ∃ t ∈ line (σ n) L u, t.id = p.id ∧ (σ (moment t)).posts p.id = some p ∧
        (σ (moment t)).deleted p.id = false) ∧
    (((line (σ n) L u).map Tiny.id).Nodup → (out.map Post.id).Nodup) := by
  have all : ∀ n, Consistent f (σ n) ∧ Buried (σ n) := by
    intro n
    induction n with
    | zero => exact ⟨h0, hb⟩
    | succ n ih => exact micros_safe (hσ n) ih.1 ih.2
  have ids : ∀ t p, (σ (moment t)).posts t.id = some p → p.id = t.id := fun t p h =>
    ((all _).1.posts _ _ h).1
  refine ⟨fun p hp => ?_, fun hn => ?_⟩
  · obtain ⟨hp, hok⟩ := List.mem_filter.1 (List.mem_of_mem_take hp)
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hp
    obtain ⟨ht, hx⟩ := List.mem_filter.1 (List.mem_of_mem_take ht)
    have hf := List.all_eq_true.1 (List.all_takeWhile (l := (line (σ n) L u).reverse)) t ht
    have hm := List.mem_reverse.1 ((List.takeWhile_sublist _).mem ht)
    obtain ⟨a1, a2, -⟩ := line_facts (all n).1 hu hm
    obtain ⟨b1, b2, b3, -⟩ := (all _).1.posts _ _ e
    rw [b1] at b2 b3
    simp only [decide_eq_true_eq] at hf
    refine ⟨b2.symm.trans a1, by omega, by rw [b1]; simpa using hx, hok, t, hm, b1.symm,
      by rw [b1]; exact e, ?_⟩
    rw [b1]
    cases hd : (σ (moment t)).deleted t.id with
    | false => rfl
    | true => rw [(all _).2 _ hd] at e; simp at e
  · have fm : ∀ l : List Tiny, ((l.filterMap fun t => (σ (moment t)).posts t.id).map Post.id).Sublist
        (l.map Tiny.id) := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih =>
        cases hp : (σ (moment t)).posts t.id with
        | none => simp only [List.filterMap_cons, hp]; exact ih.cons _
        | some p =>
          simp only [List.filterMap_cons, hp, List.map_cons, ids t p hp]; exact ih.cons_cons _
    have hr : ((line (σ n) L u).reverse.map Tiny.id).Nodup := by
      rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 hn
    exact hr.sublist ((((List.take_sublist ..).trans List.filter_sublist).map _).trans ((fm _).trans
      (((List.take_sublist ..).trans (List.filter_sublist.trans (List.takeWhile_sublist _))).map _)))

/-- A delete that finished before the read began, and is not yet trimmed, is always honoured. -/
theorem finished_delete_wins {f : Facts} {σ : Nat → Store} (h0 : Consistent f (σ 0))
    (hb : Buried (σ 0)) (hσ : ∀ n, Micros f (σ n) (σ (n + 1))) {L : Line} {u : Nat} (hu : u ≠ 0)
    (n : Nat) (moment : Tiny → Nat) (ok : Post → Bool) (r : Read) (scan per : Nat) {i : Nat}
    (hd : ∀ t, (σ (moment t)).deleted i) {p : Post}
    (hp : p ∈ scanLive (fun t => (σ (moment t)).posts t.id) ok r scan per (line (σ n) L u)) :
    p.id ≠ i := by
  obtain ⟨-, -, -, -, t, -, -, -, h⟩ := (concurrent_read_sound h0 hb hσ hu n moment ok r scan per).1 p hp
  rintro rfl; rw [hd t] at h; simp at h

/-! ## Kafka intake (kafka/tweet_events_listener_v2.rs) -/

/-- `deserialize_batch`: anything with a reply target counts as a reply. -/
def normalize (p : Post) : Post :=
  { p with isReply := p.isReply || p.replyTo.isSome || p.replyUser.isSome }

/-- So a post on the original line never has a parent, and skipping the reply rule there is safe. -/
theorem original_has_no_parent {p : Post} (h : isOriginal (normalize p)) (posts : Nat → Option Post)
    (fl : List Nat) : (normalize p).replyTo = none ∧ replyOk posts fl (normalize p) := by
  have : p.replyTo = none := by
    cases e : p.replyTo with
    | none => rfl
    | some r => simp [isOriginal, normalize, e] at h
  simp [normalize, this, replyOk]

/-- One successful poll of a consumer thread: (waiting, applied). `caught` is true on the single
poll where the thread first sees a small lag. -/
def poll {α : Type} (batch : Nat) (st : List α × List α) (x : Bool × List α) : List α × List α :=
  let buffer := st.1 ++ x.2
  if batch ≤ buffer.length ∨ (x.1 ∧ buffer ≠ []) then ([], st.2 ++ buffer) else (buffer, st.2)

/-- **Nothing is lost or reordered, but up to `batch - 1` events wait.** -/
theorem poll_spec {α : Type} {batch : Nat} (hb : 0 < batch) (polls : List (Bool × List α)) :
    let st := polls.foldl (poll batch) ([], [])
    st.2 ++ st.1 = polls.flatMap (·.2) ∧ st.1.length < batch := by
  have gen : ∀ (polls : List (Bool × List α)) (st : List α × List α), st.1.length < batch →
      (polls.foldl (poll batch) st).2 ++ (polls.foldl (poll batch) st).1 =
        st.2 ++ st.1 ++ polls.flatMap (·.2) ∧ (polls.foldl (poll batch) st).1.length < batch := by
    intro polls
    induction polls with
    | nil => intro st h; simp [h]
    | cons x xs ih =>
      intro st h
      rw [List.foldl_cons]
      have h1 : (poll batch st x).1.length < batch := by
        unfold poll; dsimp only; split
        · exact hb
        · rename_i hn; simp only [not_or] at hn; dsimp only; omega
      have h2 : (poll batch st x).2 ++ (poll batch st x).1 = st.2 ++ st.1 ++ x.2 := by
        unfold poll; dsimp only; split <;> simp
      obtain ⟨a, b⟩ := ih _ h1
      exact ⟨by rw [a, h2]; simp, b⟩
  simpa using gen polls ([], []) hb

/-- **There is no time limit on that wait.** After catch-up, while fewer than `batch` events have
arrived, a deletion among them has no effect, however many polls pass. The published batch is
1,000 per consumer thread. -/
theorem small_batches_wait {α : Type} {batch : Nat} (polls : List (List α))
    (h : (polls.flatten).length < batch) :
    (polls.map (false, ·)).foldl (poll batch) ([], []) = (polls.flatten, []) := by
  have gen : ∀ (polls : List (List α)) (b : List α), (b ++ polls.flatten).length < batch →
      (polls.map (false, ·)).foldl (poll batch) (b, []) = (b ++ polls.flatten, []) := by
    intro polls
    induction polls with
    | nil => intro b _; simp
    | cons x xs ih =>
      intro b h
      have : poll batch (b, []) (false, x) = (b ++ x, []) := by
        have : ¬batch ≤ (b ++ x).length := by simp at h ⊢; omega
        unfold poll; simp only [this, Bool.false_eq_true, false_and, or_false, ite_false]
      rw [List.map_cons, List.foldl_cons, this, ih _ (by simpa using h)]; simp
  simpa using gen polls [] (by simpa using h)

/-! ## The feeder (kafka/tweet_events_listener.rs) -/

inductive Media where
  | video (millis : Option Int)
  | other

/-- `is_eligible_video`: exactly one attachment, a video of at least five seconds. -/
def eligibleVideo : List Media → Bool
  | [.video (some ms)] => decide (5000 ≤ ms)
  | _ => false

inductive Upstream where
  | create (p : Post) (nullcast : Bool) (media : List Media)
  | delete (id : Nat) (created : Int)
  | quotedDelete (quoting : Nat)
  | other

/-- `process_message_batch` for one event. -/
def feeder (now ret : Int) : Upstream → Option Event
  | .create p nullcast media =>
    if nullcast then none else some (.insert { p with hasVideo := eligibleVideo media })
  | .delete id created => if ret < now - created then none else some (.delete id now)
  | .quotedDelete quoting => some (.delete quoting now)
  | .other => none

/-- A deletion the feeder skips was for a post the store refuses from then on. This assumes both
machines' clocks agree and the store reads its clock later. -/
theorem skipped_delete_harmless {now ret created : Int} {id : Nat}
    (h : feeder now ret (.delete id created) = none) {later : Int} (hl : now ≤ later) {p : Post}
    (hp : p.created = created) : admissible later ret p = false := by
  simp only [feeder] at h
  split at h
  · simp only [admissible, decide_eq_false_iff_not]; omega
  · simp at h

/-- **Deleting a quoted post removes the posts quoting it.** The feeder turns the event into a
deletion of the quoting post, which was not deleted, and no reply holds that post afterwards. -/
theorem quoted_delete_removes_quoter {E : Env} {w : World} (hw : Reach E w) (now : Int) (i : Nat)
    (hc : (E.post i).created ≤ now) :
    feeder now E.ret (.quotedDelete i) = some (.delete i now) ∧
    ∀ (l : Limits) (t : Int) (q : Request) (r₁ r₂ : Nat) (out : List Post), 0 ∉ q.following →
      Replies l (markDeleted w.store i now) t E.ret q r₁ r₂ out → ∀ p ∈ out, p.id ≠ i := by
  refine ⟨rfl, fun l t q r₁ r₂ out h0 h p hp e => ?_⟩
  exact ((reply_sound (hw.delete i now hc) h0 h).2.2 p hp).2.2 (by simp [e])

end ForYou.InNetwork
