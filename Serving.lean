import Std
import Phoenix

/-!
Phoenix ranking server at xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122:
from a request's IDs to batch rows, embedding rows, and the reply for each candidate.

The network is a parameter. Batching results assume that its output for one batch row
depends on that row only. Source map, assumptions and gaps: notes/Serving.md.
-/

namespace Serving

/-! ## IDs to embedding-table rows
`HashTableConfig::hash_item_id` and its user and author twins (model_config.rs), and
`_hash_ids_batch` (recsys_embedding.py). Release Rust and numba both wrap at 64 bits. -/

structure HashKey where
  scale : Int
  bias : Int
  modulus : Int

def wrap (x : Int) : Int := x.bmod (2 ^ 64)
def mixed (k : HashKey) (id : Int) : Int := wrap (wrap (id * k.scale) + k.bias)

-- Rust `%` truncates, so the source adds the modulus back when negative.
def rustResidue (k : HashKey) (id : Int) : Int :=
  let r := (mixed k id).tmod k.modulus
  if r < 0 then r + k.modulus else r

def rustHash (k : HashKey) (size offset : Nat) (id : Int) : Int :=
  if id = 0 then 0
  else ((rustResidue k id).tmod (size - 1) + 1 + offset).bmod (2 ^ 32)

-- Python `%` floors. The trainer adds the offset afterwards, except to 0.
def trainHash (k : HashKey) (size offset : Nat) (id : Int) : Int :=
  let b := if id = 0 then 0 else ((mixed k id).fmod k.modulus).fmod (size - 1) + 1
  if b = 0 then 0 else b + offset

theorem rustResidue_eq (k : HashKey) (id : Int) (hm : 0 < k.modulus) :
    rustResidue k id = (mixed k id).emod k.modulus := by
  simp only [rustResidue]
  generalize mixed k id = x
  have h := Int.tmod_eq_emod (a := x) (b := k.modulus)
  have h0 := Int.emod_nonneg x (Int.ne_of_gt hm)
  have h1 := Int.emod_lt_of_pos x hm
  have e : x.emod k.modulus = x % k.modulus := rfl
  rw [e, h]
  split <;> split <;> omega

theorem bucket_bounds {size : Nat} (hs : 2 ≤ size) (x : Int) :
    0 ≤ x.emod (size - 1) ∧ x.emod (size - 1) < size - 1 :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem rustHash_eq (k : HashKey) {size offset : Nat} {id : Int} (hm : 0 < k.modulus)
    (hs : 2 ≤ size) (hfit : offset + size ≤ 2 ^ 31) (hid : id ≠ 0) :
    rustHash k size offset id = ((mixed k id).emod k.modulus).emod (size - 1) + 1 + offset := by
  have h0 : 0 ≤ (mixed k id).emod k.modulus := Int.emod_nonneg _ (Int.ne_of_gt hm)
  have b := bucket_bounds hs ((mixed k id).emod k.modulus)
  simp only [rustHash, hid, ite_false, rustResidue_eq k id hm, Int.tmod_eq_emod_of_nonneg h0]
  change Int.bmod (((mixed k id).emod k.modulus).emod (size - 1) + 1 + offset) _ = _
  rw [Int.bmod_eq_of_le] <;> omega

/-- The server and the trainer send an ID to the same embedding row. -/
theorem hash_matches_training (k : HashKey) {size offset : Nat} (id : Int) (hm : 0 < k.modulus)
    (hs : 2 ≤ size) (hfit : offset + size ≤ 2 ^ 31) :
    rustHash k size offset id = trainHash k size offset id := by
  by_cases hid : id = 0
  · simp [rustHash, trainHash, hid]
  · have b := bucket_bounds hs ((mixed k id).emod k.modulus)
    rw [rustHash_eq k hm hs hfit hid]
    simp only [trainHash, hid, ite_false]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hm),
      Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ size - 1 by omega)]
    change _ = if ((mixed k id).emod k.modulus).emod (size - 1) + 1 = 0 then 0 else _
    rw [ite_eq_right (by omega)]
    rfl

/-- A real ID lands strictly inside its own table's range. -/
theorem hash_range (k : HashKey) {size offset : Nat} {id : Int} (hm : 0 < k.modulus)
    (hs : 2 ≤ size) (hfit : offset + size ≤ 2 ^ 31) (hid : id ≠ 0) :
    offset < rustHash k size offset id ∧ rustHash k size offset id < offset + size := by
  have b := bucket_bounds hs ((mixed k id).emod k.modulus)
  rw [rustHash_eq k hm hs hfit hid]; omega

/-- Row 0 means "no ID" and nothing else. The padding masks rely on this. -/
theorem hash_zero_iff (k : HashKey) {size offset : Nat} {id : Int} (hm : 0 < k.modulus)
    (hs : 2 ≤ size) (hfit : offset + size ≤ 2 ^ 31) : rustHash k size offset id = 0 ↔ id = 0 := by
  constructor
  · intro h
    by_cases hid : id = 0
    · exact hid
    · have := hash_range k hm hs hfit hid; omega
  · intro h; simp [rustHash, h]

/-- Users, posts and authors never share a row, if the post hash uses at most the post table. -/
theorem tables_disjoint (ku ki ka : HashKey) {U I A buckets : Nat} {u i a : Int}
    (hm : 0 < ku.modulus ∧ 0 < ki.modulus ∧ 0 < ka.modulus) (hU : 2 ≤ U) (hI : 2 ≤ buckets)
    (hb : buckets ≤ I) (hA : 2 ≤ A) (hfit : 65 + U + I + A ≤ 2 ^ 31)
    (hu : u ≠ 0) (hi : i ≠ 0) (ha : a ≠ 0) :
    rustHash ku U 65 u < rustHash ki buckets (65 + U) i ∧
    rustHash ki buckets (65 + U) i < rustHash ka A (65 + U + I) a ∧
    rustHash ka A (65 + U + I) a < 65 + U + I + A := by
  have h1 := hash_range ku (offset := 65) hm.1 hU (by omega) hu
  have h2 := hash_range ki (offset := 65 + U) hm.2.1 hI (by omega) hi
  have h3 := hash_range ka (offset := 65 + U + I) hm.2.2 hA (by omega) ha
  omega

/-- The published post hash overflows 64 bits on an ID of today's size. A build with overflow
checks would panic here. The engine is built in release mode, which wraps. -/
theorem published_hash_overflows :
    ¬ (2000000000000000000 : Int) * 2161410491 < 2 ^ 63 ∧
    rustHash ⟨2161410491, 1935840681, 2361375383⟩ 100000 100065 2000000000000000000 =
      trainHash ⟨2161410491, 1935840681, 2361375383⟩ 100000 100065 2000000000000000000 := by
  decide +kernel

/-! ## Packing rows
Both history loops and the candidate loop write a kept entry at the next free slot of a
zero-filled array, then move on. -/

def place (ok : ε → Bool) (f : ε → β) (s : Nat × List β) (e : ε) : Nat × List β :=
  if ok e then (s.1 + 1, s.2.set s.1 (f e)) else s

def packed (n : Nat) (zero : β) (ok : ε → Bool) (f : ε → β) (xs : List ε) : Nat × List β :=
  xs.foldl (place ok f) (0, List.replicate n zero)

theorem foldl_place (ok : ε → Bool) (f : ε → β) (zero : β) (xs : List ε) :
    ∀ (done : List β) (m : Nat), (xs.filter ok).length ≤ m →
      xs.foldl (place ok f) (done.length, done ++ List.replicate m zero) =
        (done.length + (xs.filter ok).length,
         done ++ (xs.filter ok).map f ++ List.replicate (m - (xs.filter ok).length) zero) := by
  induction xs with
  | nil => intro done m _; simp
  | cons x xs ih =>
    intro done m hm
    by_cases hx : ok x = true
    · simp only [List.filter_cons_of_pos hx, List.length_cons] at hm ⊢
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := ih (done ++ [f x]) m (by omega)
      simp only [List.length_append, List.length_singleton] at this
      simp only [List.foldl_cons, place, hx, ite_true, List.replicate_succ,
        List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
      rw [show done ++ f x :: List.replicate m zero = done ++ [f x] ++ List.replicate m zero by simp,
        this]
      simp; omega
    · have hx' : ok x = false := by simpa using hx
      simp only [List.filter_cons_of_neg hx] at hm ⊢
      simpa [List.foldl_cons, place, hx'] using ih done m hm

theorem packed_eq (n : Nat) (zero : β) (ok : ε → Bool) (f : ε → β) (xs : List ε)
    (h : (xs.filter ok).length ≤ n) :
    packed n zero ok f xs = ((xs.filter ok).length,
      (xs.filter ok).map f ++ List.replicate (n - (xs.filter ok).length) zero) := by
  simpa [packed] using foldl_place ok f zero xs [] n h

theorem packed_map (n : Nat) (zero : β) (ok : ε → Bool) (f : ε → β) (g : δ → ε) (xs : List δ) :
    packed n zero ok f (xs.map g) = packed n zero (ok ∘ g) (f ∘ g) xs := by
  simp only [packed, List.foldl_map]; rfl

/-! ## History
`compute_for_item` reads protobuf events. `compute_from_columnar_bytes` reads Arrow rows. -/

abbrev Ids := Int × Int   -- tweet, author

def usable (e : Ids) : Bool := e.1 != 0 && e.2 != 0

def window (H : Nat) (xs : List ε) : List ε := xs.drop (xs.length - H)

-- An event without tweet info is skipped, like one with zero IDs.
def protoIds : Option Ids → Ids := (·.getD (0, 0))

def protoHistory (H : Nat) (zero : β) (f : Ids → β) (events : List (Option Ids)) : Nat × List β :=
  packed H zero (fun e => e.isSome && usable (protoIds e)) (f ∘ protoIds) (window H events)

-- A missing or mistyped column reads as 0 on every row.
structure Columns where
  rows : Nat
  tweet : Option (List Int)
  author : Option (List Int)

def Columns.at (c : Columns) (r : Nat) : Ids :=
  ((c.tweet.map (·.getD r 0)).getD 0, (c.author.map (·.getD r 0)).getD 0)

def columnarHistory (H : Nat) (zero : β) (f : Ids → β) (c : Columns) : Nat × List β :=
  packed H zero (usable ∘ c.at) (f ∘ c.at) ((List.range c.rows).drop (c.rows - H))

theorem window_kept_le (H : Nat) (ok : ε → Bool) (xs : List ε) :
    ((window H xs).filter ok).length ≤ H := by
  have := List.length_filter_le ok (window H xs)
  simp only [window, List.length_drop] at *; omega

/-- The stored history is the usable events among the last `H`, oldest first, from slot 0. The rest
is zero. `f` is any value computed from the two IDs. `packed_eq` covers the other features. -/
theorem protoHistory_eq (H : Nat) (zero : β) (f : Ids → β) (events : List (Option Ids)) :
    let kept := ((window H events).map protoIds).filter usable
    protoHistory H zero f events =
      (kept.length, kept.map f ++ List.replicate (H - kept.length) zero) := by
  have skip : (fun e => e.isSome && usable (protoIds e)) = usable ∘ protoIds := by
    funext e; cases e <;> simp [usable, protoIds]
  simp only [protoHistory, skip]
  rw [← packed_map, packed_eq]
  have := window_kept_le H (usable ∘ protoIds) events
  simpa [List.filter_map] using this

/-- Arrow rows that carry the same IDs give the same slots, values and count. -/
theorem columnar_eq_proto (H : Nat) (zero : β) (f : Ids → β) (c : Columns)
    (events : List (Option Ids)) (hlen : c.rows = events.length)
    (same : ∀ r (h : r < events.length), c.at r = protoIds events[r]) :
    columnarHistory H zero f c = protoHistory H zero f events := by
  have rows : (List.range c.rows).map c.at = events.map protoIds := by
    apply List.ext_getElem (by simp [hlen])
    intro r h1 h2
    simp only [List.length_map] at h2
    simpa using same r h2
  have skip : (fun e => e.isSome && usable (protoIds e)) = usable ∘ protoIds := by
    funext e; cases e <;> simp [usable, protoIds]
  simp only [columnarHistory, protoHistory, window, skip]
  rw [← packed_map, ← packed_map, List.map_drop, List.map_drop, rows, hlen]

/-- Without a readable author or tweet column the history is empty, and nothing fails. -/
theorem missing_column_empties (H : Nat) (zero : β) (f : Ids → β) (c : Columns)
    (h : c.tweet = none ∨ c.author = none) :
    columnarHistory H zero f c = (0, List.replicate H zero) := by
  have skip : ∀ r, usable (c.at r) = false := by
    intro r; rcases h with h | h <;> simp [usable, Columns.at, h]
  have nil : ∀ xs : List Nat, xs.filter (usable ∘ c.at) = [] := by
    intro xs; simp [List.filter_eq_nil_iff, skip]
  rw [columnarHistory, packed_eq _ _ _ _ _ (by simp [nil])]
  simp [nil]

-- What `StreamReader` gives: an error before the first batch, or the batches in order.
inductive Arrow where
  | broken
  | batches (bs : List (List Ids))

/-- Which events the engine packs (python.rs `handle_request`). `none` is an absent or empty
columnar field. -/
def chosen (columnar : Option Arrow) (sequence : List Ids) : List Ids :=
  match columnar with
  | none | some .broken => sequence
  | some (.batches bs) => bs.head?.getD []

def history (H : Nat) (zero : β) (f : Ids → β) (columnar : Option Arrow) (sequence : List Ids) :
    Nat × List β :=
  packed H zero usable f (window H (chosen columnar sequence))

theorem history_eq (H : Nat) (zero : β) (f : Ids → β) (columnar : Option Arrow)
    (sequence : List Ids) :
    let kept := (window H (chosen columnar sequence)).filter usable
    history H zero f columnar sequence =
      (kept.length, kept.map f ++ List.replicate (H - kept.length) zero) :=
  packed_eq _ _ _ _ _ (window_kept_le _ _ _)

-- `compute_for_item` falls back to the sequence's user. `compute_from_columnar_bytes` does not.
def viewer (columnar : Option Arrow) (setUser sequenceUser : Int) : Int :=
  match columnar with
  | some (.batches _) => setUser
  | _ => if setUser ≠ 0 then setUser else sequenceUser

/-- The two formats name the same user exactly when the candidate set has one, or neither does. -/
theorem viewer_agrees (bs : List (List Ids)) (setUser sequenceUser : Int) :
    viewer (some (.batches bs)) setUser sequenceUser = viewer none setUser sequenceUser ↔
      setUser ≠ 0 ∨ sequenceUser = 0 := by
  simp only [viewer]; split <;> omega

/-- Only the first Arrow batch is read. If a stream splits a history of at most `H` usable events,
the newer part is lost. -/
theorem later_batches_lost (H : Nat) (zero : β) (f : Ids → β) (old new sequence : List Ids)
    (hu : ∀ e ∈ old ++ new, usable e = true) (hH : (old ++ new).length ≤ H) :
    (history H zero f (some (.batches [old, new])) sequence).1 = old.length ∧
    (history H zero f (some (.batches [old ++ new])) sequence).1 = old.length + new.length := by
  have w : ∀ xs : List Ids, xs.length ≤ H → window H xs = xs := by
    intro xs h; simp [window, Nat.sub_eq_zero_of_le h]
  have ho : old.length ≤ H := by simp at hH; omega
  constructor
  · rw [history_eq]
    simp only [chosen, List.head?_cons, Option.getD_some, w _ ho]
    rw [List.filter_eq_self.mpr fun e he => hu e (List.mem_append_left _ he)]
  · rw [history_eq]
    simp only [chosen, List.head?_cons, Option.getD_some, w _ hH]
    rw [List.filter_eq_self.mpr hu, List.length_append]

/-- A readable Arrow stream with no rows wins over a protobuf history sent beside it. -/
theorem empty_stream_hides_sequence (H : Nat) (zero : β) (f : Ids → β) (sequence : List Ids)
    (bs : List (List Ids)) (h : bs.head?.getD [] = []) :
    history H zero f (some (.batches bs)) sequence = (0, List.replicate H zero) := by
  rw [history_eq]; simp [chosen, h, window]

/-! ## Candidates
`new_with_candidates` writes candidate j at slot j and drops those past `C`. -/

def candidateRow (C : Nat) (zero : β) (f : γ → β) (cands : List γ) : List β :=
  (packed C zero (fun _ => true) f (cands.take C)).2

theorem candidateRow_eq (C : Nat) (zero : β) (f : γ → β) (cands : List γ) :
    candidateRow C zero f cands =
      (cands.take C).map f ++ List.replicate (C - cands.length) zero := by
  have t : (cands.take C).filter (fun _ => true) = cands.take C := by simp
  rw [candidateRow, packed_eq _ _ _ _ _ (by rw [t, List.length_take]; omega)]
  simp only [t, List.length_take]
  congr 2; omega

theorem candidateRow_length (C : Nat) (zero : β) (f : γ → β) (cands : List γ) :
    (candidateRow C zero f cands).length = C := by
  rw [candidateRow_eq]; simp; omega

theorem candidateRow_slot (C : Nat) (zero : β) (f : γ → β) (cands : List γ) (j : Nat) (hj : j < C) :
    (candidateRow C zero f cands)[j]? = some ((cands[j]?.map f).getD zero) := by
  rw [candidateRow_eq]
  by_cases h : j < cands.length
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [h, hj]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_replicate]; omega

-- `num_real_candidates` counts slots up to the first zero hash. `repeat_query_into` fills those.
def queried (row : List Int) : Nat := (row.takeWhile (· != 0)).length

theorem takeWhile_reaches (p : β → Bool) (xs : List β) (j : Nat) :
    j < (xs.takeWhile p).length ↔ j < xs.length ∧ ∀ i, i ≤ j → ∀ x, xs[i]? = some x → p x = true := by
  induction xs generalizing j with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : p y = true
    · rw [List.takeWhile_cons_of_pos hy]
      cases j with
      | zero =>
        simp only [List.length_cons, Nat.zero_lt_succ, true_and, true_iff]
        intro i hi x hx
        obtain rfl : i = 0 := by omega
        simp at hx; exact hx ▸ hy
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right, ih]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun i hi x hx => ?_⟩
          cases i with
          | zero => simp at hx; exact hx ▸ hy
          | succ i => exact h2 i (by omega) x (by simpa using hx)
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i hi x hx => h2 (i + 1) (by omega) x (by simpa using hx)⟩
    · rw [List.takeWhile_cons_of_neg hy]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_and]
      intro _ h; exact hy (h 0 (Nat.zero_le _) y (by simp))

/-- A candidate gets the search query embedding exactly when it and every candidate before it has a
nonzero ID. One zero ID removes the query from all later candidates. -/
theorem query_reaches (C : Nat) (h : Int → Int) (h0 : ∀ id, h id = 0 ↔ id = 0) (ids : List Int)
    (j : Nat) (hj : j < C) (hn : j < ids.length) :
    j < queried (candidateRow C 0 h ids) ↔ ∀ i, i ≤ j → ids[i]? ≠ some 0 := by
  rw [queried, takeWhile_reaches, candidateRow_length]
  constructor
  · rintro ⟨_, all⟩ i hi e
    have := all i hi (h 0) (by rw [candidateRow_slot _ _ _ _ _ (by omega), e]; simp)
    simp [(h0 0).mpr rfl] at this
  · intro all
    refine ⟨hj, fun i hi x hx => ?_⟩
    rw [candidateRow_slot _ _ _ _ _ (by omega), List.getElem?_eq_getElem (by omega)] at hx
    simp only [Option.map_some, Option.getD_some, Option.some.injEq] at hx
    have ne : ids[i]'(by omega) ≠ 0 := fun e => all i hi (by rw [List.getElem?_eq_getElem (by omega), e])
    simp only [bne_iff_ne]
    exact fun e => ne ((h0 _).mp (hx.trans e))

/-! ## Batches
The runner picks a bucket, then `compute_batch_inputs_rust_quick` copies item i into row i of a
reused buffer. Rows past the last item keep an earlier batch's data. -/

def selectBucket (buckets : List Nat) (n : Nat) : Nat :=
  (buckets.find? (n ≤ ·)).getD (buckets.getLast?.getD 0)

/-- With sorted buckets, a batch no larger than the last one gets the smallest bucket that fits. -/
theorem selectBucket_fits (buckets : List Nat) (n : Nat) (sorted : buckets.Pairwise (· ≤ ·))
    (h : ∃ b ∈ buckets, n ≤ b) :
    selectBucket buckets n ∈ buckets ∧ n ≤ selectBucket buckets n ∧
      ∀ b ∈ buckets, n ≤ b → selectBucket buckets n ≤ b := by
  induction buckets with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : n ≤ a
    · have e : selectBucket (a :: as) n = a := by simp [selectBucket, ha]
      rw [e]
      refine ⟨by simp, ha, fun b hb _ => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp sorted).1 b hb
    · obtain ⟨b, hb, hn⟩ := h
      have hb' : b ∈ as := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd hn ha
        · exact hb
      obtain ⟨c, hc⟩ : ∃ c, as.find? (n ≤ ·) = some c := by
        cases hf : as.find? (n ≤ ·) with
        | some c => exact ⟨c, rfl⟩
        | none => exact absurd hn (by simpa using List.find?_eq_none.mp hf b hb')
      have e : selectBucket (a :: as) n = selectBucket as n := by
        simp [selectBucket, ha, hc]
      obtain ⟨h1, h2, h3⟩ := ih (List.pairwise_cons.mp sorted).2 ⟨b, hb', hn⟩
      rw [e]
      refine ⟨List.mem_cons_of_mem _ h1, h2, fun c hc hn => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hn ha
      · exact h3 c hc hn

def copyRows : List ρ → List ρ → List ρ
  | [], _ => []
  | old, [] => old
  | _ :: old, new :: rest => new :: copyRows old rest

theorem copyRows_eq (old new : List ρ) :
    copyRows old new = new.take old.length ++ old.drop new.length := by
  induction old generalizing new with
  | nil => simp [copyRows]
  | cons o os ih => cases new with
    | nil => simp [copyRows]
    | cons n ns => simp [copyRows, ih]

/-! ## Replies
`PredictRequestBatch::reply`. `entry` builds one `NextActionDistribution` from the candidate, its
output row and its continuous row, using the request's own options. -/

structure Request (γ : Type) where
  user : Int
  cands : List γ

def replyOne (entry : Request γ → γ → α → α → δ) (r : Request γ) (out : List α × List α) :
    Int × List δ :=
  (r.user, ((out.1.zip r.cands).zip out.2).map fun x => entry r x.1.2 x.1.1 x.2)

def replyBatch (entry : Request γ → γ → α → α → δ) (n : Nat) (items : List (Request γ))
    (outs : List (List α × List α)) : List (Int × List δ) :=
  ((items.zip outs).take n).map fun x => replyOne entry x.1 x.2

/-- One batch through the server. `row` builds a request's inputs and `net` maps one row. -/
def serve (entry : Request γ → γ → α → α → δ) (row : Request γ → ρ) (net : ρ → List α × List α)
    (buffer : List ρ) (items : List (Request γ)) : List (Int × List δ) :=
  replyBatch entry items.length items ((copyRows buffer (items.map row)).map net)

def alone (entry : Request γ → γ → α → α → δ) (row : Request γ → ρ) (net : ρ → List α × List α)
    (r : Request γ) : Int × List δ :=
  replyOne entry r (net (row r))

theorem zip_map_append (f : ε → β) (n : Nat) (xs : List ε) (tail : List β)
    (h : n < xs.length → tail = []) :
    xs.zip ((xs.take n).map f ++ tail) = (xs.take n).map (fun x => (x, f x)) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp [h (by simp)]
    | succ n =>
      simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.zip_cons_cons]
      rw [ih n (by simpa using h)]

/-- Reply i is what request i would get alone, for as many requests as the buffer has rows. Other
requests, the bucket size and leftover rows have no effect. A request past the last row gets no
reply. Its client sees an internal error, never another request's scores. -/
theorem serve_eq (entry : Request γ → γ → α → α → δ) (row : Request γ → ρ)
    (net : ρ → List α × List α) (buffer : List ρ) (items : List (Request γ)) :
    serve entry row net buffer items =
      (items.take buffer.length).map (alone entry row net) := by
  have tail : buffer.length < items.length →
      (buffer.drop (items.map row).length).map net = [] := by
    intro h; rw [List.drop_of_length_le (by simp; omega)]; rfl
  simp only [serve, replyBatch, copyRows_eq, List.map_append, ← List.map_take, List.map_map]
  rw [zip_map_append (net ∘ row) buffer.length items _ tail, List.take_of_length_le (by simp; omega)]
  rw [List.map_map]; rfl

theorem batch_eq_alone (entry : Request γ → γ → α → α → δ) (row : Request γ → ρ)
    (net : ρ → List α × List α) (buffer : List ρ) (items : List (Request γ))
    (fits : items.length ≤ buffer.length) :
    serve entry row net buffer items = items.map (alone entry row net) := by
  rw [serve_eq, List.take_of_length_le fits]

/-- Entry j is built from candidate j and output slot j. There are `min n C` entries, so candidates
past the slot count are missing without an error. A request with none gets an empty reply. -/
theorem reply_entry (entry : Request γ → γ → α → α → δ) (r : Request γ) (out : List α × List α)
    (C : Nat) (h1 : out.1.length = C) (h2 : out.2.length = C) :
    (replyOne entry r out).1 = r.user ∧
    (replyOne entry r out).2.length = min r.cands.length C ∧
    ∀ j (hr : j < r.cands.length) (hC : j < C),
      (replyOne entry r out).2[j]? =
        some (entry r r.cands[j] (out.1[j]'(h1 ▸ hC)) (out.2[j]'(h2 ▸ hC))) := by
  refine ⟨rfl, by simp [replyOne, h1, h2]; omega, fun j hr hC => ?_⟩
  have z : ((out.1.zip r.cands).zip out.2)[j]? =
      some ((out.1[j]'(h1 ▸ hC), r.cands[j]), out.2[j]'(h2 ▸ hC)) := by
    rw [List.getElem?_eq_getElem (by simp; omega)]; simp
  simp only [replyOne, List.getElem?_map, z, Option.map_some]

/-- Input to output. With at most one row per request, reply i names request i's user. Its entry j
is candidate j with the network's output at slot j, and slot j of the input held candidate j. -/
theorem candidate_keeps_its_output (entry : Request γ → γ → α → α → δ) (C : Nat) (zero : β)
    (f : γ → β) (user : Request γ → υ) (net : υ × List β → List α × List α)
    (shape : ∀ x, (net x).1.length = C ∧ (net x).2.length = C)
    (buffer : List (υ × List β)) (items : List (Request γ)) (fits : items.length ≤ buffer.length)
    {i j : Nat} (hi : i < items.length) (hj : j < items[i].cands.length) (hC : j < C) :
    let r := items[i]
    let input := (user r, candidateRow C zero f r.cands)
    input.2[j]? = some (f r.cands[j]) ∧
    ∃ rep, (serve entry (fun r => (user r, candidateRow C zero f r.cands)) net buffer items)[i]? =
        some rep ∧ rep.1 = r.user ∧
      rep.2[j]? = some (entry r r.cands[j] ((net input).1[j]'((shape _).1 ▸ hC))
        ((net input).2[j]'((shape _).2 ▸ hC))) := by
  intro r input
  refine ⟨by simp [input, r, candidateRow_slot _ _ _ _ _ hC, hj], replyOne entry r (net input), ?_, rfl,
    (reply_entry entry r (net input) C (shape _).1 (shape _).2).2.2 j hj hC⟩
  rw [batch_eq_alone _ _ _ _ _ fits]
  simp [hi, alone, r, input]

/-- Slots after the last candidate are the zero row, whatever the buffer held before. -/
theorem unused_slot_is_zero (C : Nat) (zero : β) (f : γ → β) (cands : List γ) {j : Nat}
    (hn : cands.length ≤ j) (hC : j < C) : (candidateRow C zero f cands)[j]? = some zero := by
  simp [candidateRow_slot _ _ _ _ _ hC, List.getElem?_eq_none hn]

-- `return_logits_list` fills a missing index. `return_log_map` drops it.
def logitsList (missing : α) (wanted : List Nat) (dist : List α) : List α :=
  wanted.map fun k => dist[k]?.getD missing

def logitsMap (wanted : List Nat) (dist : List α) : List (Nat × α) :=
  wanted.filterMap fun k => dist[k]?.map (k, ·)

/-- Position p of the list form is always the p-th requested action. Every pair in the map form
carries the output at its own index. -/
theorem requested_actions (missing : α) (wanted : List Nat) (dist : List α) :
    (logitsList missing wanted dist).length = wanted.length ∧
    (∀ p (h : p < wanted.length),
      (logitsList missing wanted dist)[p]? = some (dist[wanted[p]]?.getD missing)) ∧
    ∀ k v, (k, v) ∈ logitsMap wanted dist ↔ k ∈ wanted ∧ dist[k]? = some v := by
  refine ⟨by simp [logitsList], fun p h => by simp [logitsList, h], fun k v => ?_⟩
  simp only [logitsMap, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h, e⟩; exact ⟨k, h, v, e, rfl, rfl⟩

/-! ## The demo's probability
The runner sends `log_sigmoid` of the logits. `reference/retrieve_then_rank.py` applies the sigmoid
`1 / (1 + exp (-x))` to that value. With `x = log p`, `exp (-x)` is `1 / p`. -/

def demoScore (p : Rat) : Rat := 1 / (1 + 1 / p)

/-- The printed probability is too low and never above 1/2. The order of candidates is right. -/
theorem demo_understates {p q : Rat} (hp : 0 < p) (h1 : p ≤ 1) (hq : 0 < q) :
    demoScore p = p / (1 + p) ∧ demoScore p < p ∧ demoScore p ≤ 1 / 2 ∧
      (demoScore p < demoScore q ↔ p < q) := by
  have eq : ∀ {x : Rat}, 0 < x → demoScore x = x / (1 + x) := by
    intro x hx; unfold demoScore; grind
  have up : 0 < 1 + p := by grind
  have uq : 0 < 1 + q := by grind
  rw [eq hp, eq hq]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [Rat.div_lt_iff up]; have := Rat.mul_pos hp hp; grind
  · refine Rat.not_lt.mp ?_
    rw [Rat.lt_div_iff up]; grind
  · rw [Rat.div_lt_iff up, show q / (1 + q) * (1 + p) = q * (1 + p) / (1 + q) by grind,
      Rat.lt_div_iff uq]
    grind

/-! ## Stale requests
`RequestQueue::dequeue` answers expired items with an error and batches the rest in order. -/

-- `none` for `limit` is `Duration::MAX`. A deadline replaces the staleness limit.
def isExpired (limit deadline : Option Nat) (enqueued now : Nat) : Bool :=
  match deadline, limit with
  | some d, _ => d < now
  | none, some m => m < now - enqueued
  | none, none => false

/-- An item with a deadline is never dropped before it, however long it has waited. -/
theorem kept_until_deadline (limit : Option Nat) {d enqueued now : Nat} (h : now ≤ d) :
    isExpired limit (some d) enqueued now = false := by
  simp only [isExpired, decide_eq_false_iff_not]; omega

inductive Outcome (δ : Type _) where
  | expired
  | scored (user : Int) (entries : List δ)
  | dropped

def outcomes (expired : κ → Bool) (scores : List (Int × List δ)) : List κ → List (Outcome δ)
  | [] => []
  | x :: xs => if expired x then .expired :: outcomes expired scores xs else
      match scores with
      | [] => .dropped :: outcomes expired [] xs
      | s :: rest => .scored s.1 s.2 :: outcomes expired rest xs

/-- One queue drain that fits the buffer. Each request gets the staleness error or its own scores,
so expired neighbours do not shift anyone's result. -/
theorem drain_answers_each (entry : Request γ → γ → α → α → δ) (row : Request γ → ρ)
    (net : ρ → List α × List α) (buffer : List ρ) (expired : Request γ → Bool)
    (items : List (Request γ)) (fits : items.length ≤ buffer.length) :
    outcomes expired (serve entry row net buffer (items.filter (!expired ·))) items =
      items.map fun r => if expired r then .expired
        else .scored (alone entry row net r).1 (alone entry row net r).2 := by
  rw [batch_eq_alone _ _ _ _ _ (Nat.le_trans (List.length_filter_le _ _) fits)]
  clear fits
  induction items with
  | nil => rfl
  | cons r rs ih => by_cases h : expired r = true <;> simp [outcomes, h, ih]

/-! ## Multimodal rows by device
Each device shard takes its own run of `bucket / shards` requests. A shard with at least one is
cleared first. The loop never reaches a shard without any, so that one keeps its old rows. -/

def shardRows (size : Nat) (zero : ρ) (items old : List ρ) (s : Nat) : List ρ :=
  if (items.drop (s * size)).take size = [] then old
  else copyRows (List.replicate size zero) ((items.drop (s * size)).take size)

/-- Row i of the batch is row `i % size` of shard `i / size`. If that shard has a request, the row
holds item i, or zero when there is no item i. -/
theorem shard_row (size : Nat) (zero : ρ) (items old : List ρ) (i : Nat) (hs : 0 < size)
    (h : i / size * size < items.length) :
    (shardRows size zero items old (i / size))[i % size]? = some (items[i]?.getD zero) := by
  have lt := Nat.mod_lt i hs
  have e : i / size * size + i % size = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i size
  have get : ((items.drop (i / size * size)).take size)[i % size]? = items[i]? := by
    rw [List.getElem?_take_of_lt lt, List.getElem?_drop, e]
  have some : (items.drop (i / size * size)).take size ≠ [] := by
    intro n; have := congrArg List.length n
    simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
  rw [shardRows, ite_eq_right some, copyRows_eq, List.length_replicate,
    List.take_of_length_le (by simp only [List.length_take]; omega)]
  by_cases h : i % size < ((items.drop (i / size * size)).take size).length
  · rw [List.getElem?_append_left h, get]
    rw [List.getElem?_eq_getElem h] at get
    rw [← get]; rfl
  · rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_eq_none (by omega)] at get
    rw [← get]
    simp only [List.drop_replicate, List.getElem?_replicate, Option.getD_none]
    rw [ite_eq_left (by omega)]

/-- Every request's own row is correct, so old rows stay only where there is no request. -/
theorem shard_request_row (size : Nat) (zero : ρ) (items old : List ρ) {i : Nat} (hs : 0 < size)
    (hi : i < items.length) :
    (shardRows size zero items old (i / size))[i % size]? = some items[i] := by
  rw [shard_row size zero items old i hs (Nat.lt_of_le_of_lt (Nat.div_mul_le_self i size) hi)]
  simp [hi]

theorem empty_shard_keeps_old (size : Nat) (zero : ρ) (items old : List ρ) (s : Nat)
    (h : items.length ≤ s * size) : shardRows size zero items old s = old := by
  simp [shardRows, List.drop_of_length_le h]

/-! ## Embedding lookup
`embedding_gather_into` splits the row indexes by device, then by thread. `lookup_h2d_embeddings`
joins six index groups per request and the forward function slices them apart again. -/

def chunks (c : Nat) (xs : List β) : List (List β) :=
  if _h : c = 0 ∨ xs = [] then [] else xs.take c :: chunks c (xs.drop c)
termination_by xs.length
decreasing_by
  have := List.length_pos_iff.mpr (fun e => _h (Or.inr e))
  simp only [List.length_drop]; omega

theorem chunks_flatten (c : Nat) (hc : 0 < c) (xs : List β) : (chunks c xs).flatten = xs := by
  induction xs using chunks.induct c with
  | case1 xs h => rw [chunks, dite_eq_left h]; rcases h with h | h <;> simp_all
  | case2 xs h ih => rw [chunks, dite_eq_right h]; simp [ih]

-- `copy_rows`: an index past the table reads row 0.
def lookup (table : Nat → ρ) (rows i : Nat) : ρ := if i < rows then table i else table 0

def gather (table : Nat → ρ) (rows shards threads : Nat) (idx : List Nat) : List (List ρ) :=
  (chunks (idx.length / shards) idx).map fun part =>
    ((chunks ((part.length + threads - 1) / threads) part).map (·.map (lookup table rows))).flatten

/-- However the work is split, output k is the table row at index k. -/
theorem gather_eq (table : Nat → ρ) (rows shards threads : Nat) (idx : List Nat)
    (hs : 0 < shards) (hd : shards ∣ idx.length) (ht : 0 < threads) :
    (gather table rows shards threads idx).flatten = idx.map (lookup table rows) := by
  have inner : ∀ part : List Nat,
      ((chunks ((part.length + threads - 1) / threads) part).map (·.map (lookup table rows))).flatten =
        part.map (lookup table rows) := by
    intro part
    rw [← List.map_flatten]
    cases part with
    | nil => rw [chunks]; simp
    | cons p ps =>
      rw [chunks_flatten]
      exact Nat.div_pos (by simp only [List.length_cons]; omega) ht
  simp only [gather, inner]
  rw [← List.map_flatten]
  cases idx with
  | nil => rw [chunks]; simp
  | cons i is =>
    rw [chunks_flatten]
    exact Nat.div_pos (Nat.le_of_dvd (by simp) hd) hs

theorem flatten_slot (xs : List (List β)) (K : Nat) (hK : ∀ x ∈ xs, x.length = K) (j k : Nat)
    (hk : k < K) : xs.flatten[j * K + k]? = xs[j]?.bind (·[k]?) := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    have hx := hK x (by simp)
    cases j with
    | zero => simp [List.getElem?_append_left (show k < x.length by omega)]
    | succ j =>
      rw [List.flatten_cons, List.getElem?_append_right (by rw [hx, Nat.succ_mul]; omega), hx,
        show (j + 1) * K + k - K = j * K + k by rw [Nat.succ_mul]; omega,
        ih (fun y hy => hK y (by simp [hy]))]
      simp

/-- Candidate j's k-th post embedding is the table row at its own k-th hash. `before` is the two
history groups and `after` is candidate authors, user and IP. -/
theorem candidate_embedding (table : Nat → ρ) (rows K C : Nat) (hash : γ → List Nat)
    (hK : ∀ c, (hash c).length = K) (cands : List γ) (before after : List Nat) {j k : Nat}
    (hj : j < cands.length) (hC : j < C) (hk : k < K) :
    let group := (candidateRow C (List.replicate K 0) hash cands).flatten
    ((((before ++ group ++ after).map (lookup table rows)).take (before.length + C * K)).drop
      before.length)[j * K + k]? =
      some (lookup table rows ((hash cands[j])[k]'(by rw [hK]; exact hk))) := by
  intro group
  have all : ∀ x ∈ candidateRow C (List.replicate K 0) hash cands, x.length = K := by
    intro x hx
    rw [candidateRow_eq] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h; exact hK c
    · rw [(List.mem_replicate.mp h).2]; simp
  have bound : j * K + k < C * K := by
    have := Nat.mul_le_mul_right K (show j + 1 ≤ C from hC)
    rw [Nat.succ_mul] at this; omega
  have slot : group[j * K + k]? = some ((hash cands[j])[k]'(by rw [hK]; exact hk)) := by
    rw [flatten_slot _ K all j k hk, candidateRow_slot _ _ _ _ _ hC]
    simp [hj, hK, hk]
  have len : j * K + k < group.length := (List.getElem?_eq_some_iff.mp slot).1
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_map,
    List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left len, slot]
  rfl

/-! ## Several users in one row
`pack_batch` without a length distribution, as the server calls it. Each user's prefix, history and
candidates fill whole blocks. `cu u` is where user u starts. -/

def histLen (B off real : Nat) : Nat := (real + off + B - 1) / B * B - off

def cu (B pre C : Nat) (real : Nat → Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => cu B pre C real u + (pre + histLen B (pre + C) (real u) + C)

def histPos (B pre C : Nat) (real : Nat → Nat) (u t : Nat) : Nat :=
  cu B pre C real u + pre + (histLen B (pre + C) (real u) - real u) + t

def candPos (B pre C : Nat) (real : Nat → Nat) (u j : Nat) : Nat :=
  cu B pre C real u + pre + histLen B (pre + C) (real u) + j

/-- Rounding adds less than one block, fits the history region, and fills whole blocks. -/
theorem histLen_spec {B off H real : Nat} (hB : 0 < B) (hd : B ∣ off + H) (hr : real ≤ H) :
    real ≤ histLen B off real ∧ histLen B off real < real + B ∧ histLen B off real ≤ H ∧
      B ∣ off + histLen B off real := by
  have e := Nat.div_add_mod (real + off + B - 1) B
  have m := Nat.mod_lt (real + off + B - 1) hB
  have c : B * ((real + off + B - 1) / B) = (real + off + B - 1) / B * B := Nat.mul_comm _ _
  obtain ⟨q, hq⟩ := hd
  have top : (real + off + B - 1) / B ≤ q := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB, Nat.succ_mul, Nat.mul_comm q B]; omega
  have top' := Nat.mul_le_mul_right B top
  rw [Nat.mul_comm q B] at top'
  refine ⟨by unfold histLen; omega, by unfold histLen; omega, by unfold histLen; omega, ?_⟩
  exact ⟨(real + off + B - 1) / B, by unfold histLen; omega⟩

theorem cu_mono (B pre C : Nat) (real : Nat → Nat) {u v : Nat} (h : u ≤ v) :
    cu B pre C real u ≤ cu B pre C real v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by simp [cu])

/-- Users start on block boundaries and the row never outgrows its allocated length. -/
theorem cu_spec {B pre C H : Nat} {real : Nat → Nat} (hB : 0 < B) (hd : B ∣ pre + C + H)
    (hr : ∀ u, real u ≤ H) (u : Nat) :
    B ∣ cu B pre C real u ∧ cu B pre C real u ≤ u * (pre + H + C) := by
  induction u with
  | zero => simp [cu]
  | succ u ih =>
    have h := histLen_spec hB hd (hr u)
    refine ⟨?_, by rw [cu, Nat.succ_mul]; omega⟩
    rw [cu, show pre + histLen B (pre + C) (real u) + C = pre + C + histLen B (pre + C) (real u) by omega]
    exact (Nat.dvd_add_right ih.1).mpr h.2.2.2

/-- No two candidates share a token, and no candidate lands on a history token. Reading the output
back at `candidate_positions` therefore returns each candidate's own token. -/
theorem packed_slots_distinct {B pre C : Nat} {real : Nat → Nat} {u v j k : Nat}
    (hj : j < C) (hk : k < C) :
    (candPos B pre C real u j = candPos B pre C real v k ↔ u = v ∧ j = k) ∧
    ∀ t, t < real v → real v ≤ histLen B (pre + C) (real v) →
      candPos B pre C real u j ≠ histPos B pre C real v t := by
  have before : ∀ a b, a < b → cu B pre C real a + (pre + histLen B (pre + C) (real a) + C) ≤
      cu B pre C real b := fun a b h => cu_mono B pre C real (show a + 1 ≤ b from h)
  constructor
  · constructor
    · intro e
      simp only [candPos] at e
      rcases Nat.lt_trichotomy u v with h | h | h
      · have := before u v h; omega
      · subst h; exact ⟨rfl, by omega⟩
      · have := before v u h; omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro t ht hle e
    simp only [candPos, histPos] at e
    rcases Nat.lt_trichotomy u v with h | h | h
    · have := before u v h; omega
    · subst h; omega
    · have := before v u h; omega

/-! ## The 127-event boundary, from request IDs
`Phoenix.quickstart_boundary` starts from a mask. Here the mask is computed from the packed rows
the engine builds, for either history format. -/

def tokenMask (up : Nat → Bool) (hist cand : List Int) (i : Nat) : Bool :=
  if i < 2 then up i
  else if i < 130 then hist.getD (i - 2) 0 != 0
  else cand.getD (i - 130) 0 != 0

theorem tokenMask_eq (up : Nat → Bool) (post : Int → Int) (h0 : ∀ id, post id = 0 ↔ id = 0)
    (columnar : Option Arrow) (sequence : List Ids) (cands : List Int)
    (hc : cands.length ≤ 16) (hids : ∀ id ∈ cands, id ≠ 0) :
    tokenMask up (history 128 0 (post ·.1) columnar sequence).2 (candidateRow 16 0 post cands) =
      Phoenix.quickMask up ((chosen columnar sequence).map usable) cands.length := by
  have count : Phoenix.windowValid 128 ((chosen columnar sequence).map usable) =
      ((window 128 (chosen columnar sequence)).filter usable).length := by
    simp [Phoenix.windowValid, window, ← List.map_drop, List.filter_map]
  funext i
  simp only [tokenMask, Phoenix.servedMask, count]
  split
  · rfl
  rename_i h2
  split
  · rename_i h130
    rw [history_eq]
    generalize hk : (window 128 (chosen columnar sequence)).filter usable = kept
    simp only [List.getD_eq_getElem?_getD]
    by_cases h : i - 2 < kept.length
    · have mem : usable kept[i - 2] = true := by
        have all : ∀ e ∈ kept, usable e = true := by
          intro e he
          rw [← hk] at he
          exact (List.mem_filter.mp he).2
        exact all _ (List.getElem_mem h)
      have ne : kept[i - 2].1 ≠ 0 := by
        simp only [usable, Bool.and_eq_true, bne_iff_ne] at mem; exact mem.1
      rw [List.getElem?_append_left (by simpa using h)]
      have : i < 2 + kept.length := by omega
      simp [h, h0, ne, this]
    · rw [List.getElem?_append_right (by simp; omega)]
      have : ¬ i < 2 + kept.length := by omega
      simp only [List.getElem?_replicate, this, decide_false]
      split <;> simp
  · rename_i h130
    simp only [List.getD_eq_getElem?_getD, candidateRow_eq]
    by_cases h : i - 130 < cands.length
    · rw [List.getElem?_append_left (by simp; omega)]
      have ne := hids _ (List.getElem_mem h)
      have : i < 130 + cands.length := by omega
      have lt : i - 130 < 16 := by omega
      simp [h, lt, h0, ne, this]
    · rw [List.getElem?_append_right (by simp; omega)]
      have : ¬ i < 130 + cands.length := by omega
      simp only [List.getElem?_replicate, this, decide_false]
      split <;> simp

/-- Documented ranking layout: 128 history slots, up to 16 candidates with nonzero IDs. One
candidate's attention row reads another exactly when 127 of the last 128 events the engine chose
have both IDs. This holds for protobuf and for Arrow histories. -/
theorem quickstart_request_boundary (up : Nat → Bool) (post : Int → Int)
    (h0 : ∀ id, post id = 0 ↔ id = 0) (columnar : Option Arrow) (sequence : List Ids)
    (cands : List Int) (hc : cands.length ≤ 16) (hids : ∀ id ∈ cands, id ≠ 0) {a b : Nat}
    (ha : a < cands.length) (hb : b < cands.length) (hne : b ≠ a) :
    (∃ keys ∈ Phoenix.vis (Phoenix.inferRow (Phoenix.segmentIds
        (tokenMask up (history 128 0 (post ·.1) columnar sequence).2 (candidateRow 16 0 post cands))
        130 false) 128 2 (130 + a)), 130 + b ∈ keys) ↔
      127 ≤ ((window 128 (chosen columnar sequence)).filter usable).length := by
  rw [tokenMask_eq up post h0 columnar sequence cands hc hids,
    Phoenix.quickstart_boundary up _ hc (by omega) (by omega) (by omega)]
  simp [Phoenix.windowValid, window, ← List.map_drop, List.filter_map]

/-- The boundary is reachable from request bytes in either format, and one event decides it. -/
theorem boundary_reached :
    let events (n : Nat) : List Ids := List.replicate n (5, 7)
    let count (c : Option Arrow) (s : List Ids) := ((window 128 (chosen c s)).filter usable).length
    count none (events 126) = 126 ∧ count none (events 127) = 127 ∧
    count (some (.batches [events 127])) [] = 127 ∧ count (some .broken) (events 500) = 128 := by
  decide +kernel

end Serving
