/-!
Candidate retrieval at xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122: Thunder,
SimClusters ANN, the semantic-ID index, Phoenix two-tower search, the home-mixer sources and
hydrators, and phoenix-rankall.

Definitions follow the cited source functions; theorems are about these definitions.
checks/Retrieval.py runs several of them against the pinned Rust and Python. notes/Retrieval.md
has the source map, the assumptions and what is not covered.

Conventions. IDs are `Nat`, times are unbounded `Int`. Scores that are only compared are `Int`,
standing for any order-preserving image of finite floats, so NaN is out of scope. SimClusters
scores are exact `Rat`. Sorts whose tie order the source leaves open are the relation `TopK`.
-/
namespace ForYou.Retrieval

section Generic
variable {α β κ : Type}

/-! ## Selection: "sort, then take k", with the tie order left open -/

/-- `out` is what some descending sort of `xs` followed by `take k` returns. Unstable sorts,
`select_nth_unstable` and `lax.top_k` differ only in which `ys` they pick among equal scores. -/
def TopK (s : α → Int) (k : Nat) (xs out : List α) : Prop :=
  ∃ ys : List α, ys.Perm xs ∧ ys.Pairwise (fun a b => s b ≤ s a) ∧ out = ys.take k

/-- One executable choice of `TopK`: the stable one. -/
def topK (s : α → Int) (k : Nat) (xs : List α) : List α :=
  (xs.mergeSort fun a b => decide (s b ≤ s a)).take k

theorem sortDesc_pairwise (s : α → Int) (xs : List α) :
    (xs.mergeSort fun a b => decide (s b ≤ s a)).Pairwise (fun a b => s b ≤ s a) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (s b ≤ s a))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  exact h.imp (by simp)

theorem topK_spec (s : α → Int) (k : Nat) (xs : List α) : TopK s k xs (topK s k xs) :=
  ⟨_, List.mergeSort_perm .., sortDesc_pairwise s xs, rfl⟩

namespace TopK
variable {s : α → Int} {k : Nat} {xs out : List α}

theorem mem (h : TopK s k xs out) {a : α} (ha : a ∈ out) : a ∈ xs := by
  obtain ⟨ys, hp, -, rfl⟩ := h
  exact hp.mem_iff.1 (List.mem_of_mem_take ha)

theorem length (h : TopK s k xs out) : out.length = min k xs.length := by
  obtain ⟨ys, hp, -, rfl⟩ := h
  simp [hp.length_eq]

theorem sorted (h : TopK s k xs out) : out.Pairwise (fun a b => s b ≤ s a) := by
  obtain ⟨ys, -, hs, rfl⟩ := h
  exact hs.sublist (List.take_sublist ..)

theorem nodup (h : TopK s k xs out) (hx : xs.Nodup) : out.Nodup := by
  obtain ⟨ys, hp, -, rfl⟩ := h
  exact (hp.nodup_iff.2 hx).sublist (List.take_sublist ..)

/-- The unselected remainder never beats a selected item. -/
theorem split (h : TopK s k xs out) :
    ∃ rest, (out ++ rest).Perm xs ∧ ∀ a ∈ out, ∀ b ∈ rest, s b ≤ s a := by
  obtain ⟨ys, hp, hs, rfl⟩ := h
  refine ⟨ys.drop k, by simpa using hp, ?_⟩
  rw [← List.take_append_drop k ys, List.pairwise_append] at hs
  exact hs.2.2

/-- The three facts callers rely on characterize the relation. -/
theorem of_split {rest : List α} (hp : (out ++ rest).Perm xs)
    (hb : ∀ a ∈ out, ∀ b ∈ rest, s b ≤ s a) (hs : out.Pairwise fun a b => s b ≤ s a)
    (hl : out.length = min k xs.length) : TopK s k xs out := by
  refine ⟨out ++ rest.mergeSort (fun a b => decide (s b ≤ s a)),
    ((List.mergeSort_perm ..).append_left _).trans hp, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨hs, sortDesc_pairwise s rest, fun a ha b hb' => hb a ha b (by simpa using hb')⟩
  · have hl2 := hp.length_eq
    simp only [List.length_append] at hl2
    rcases Nat.lt_or_ge out.length k with h | h
    · have : rest = [] := by apply List.eq_nil_of_length_eq_zero; omega
      subst this
      simp [List.take_of_length_le (Nat.le_of_lt h)]
    · have : out.length = k := by omega
      rw [← this, List.take_left' rfl]

/-- Tie-breaking can change which equal-score item is kept, never the list of scores. -/
theorem scores_unique {out' : List α} (h : TopK s k xs out) (h' : TopK s k xs out') :
    out.map s = out'.map s := by
  obtain ⟨ys, hp, hs, rfl⟩ := h
  obtain ⟨zs, hp', hs', rfl⟩ := h'
  have : ys.map s = zs.map s := by
    apply List.Perm.eq_of_pairwise (le := fun a b : Int => b ≤ a)
    · intro a b _ _ h1 h2; omega
    · exact List.pairwise_map.2 hs
    · exact List.pairwise_map.2 hs'
    · exact (hp.trans hp'.symm).map s
  rw [List.map_take, List.map_take, this]

/-- With distinct scores the result itself is determined. -/
theorem unique {out' : List α} (h : TopK s k xs out) (h' : TopK s k xs out')
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, s a = s b → a = b) : out = out' := by
  have e := h.scores_unique h'
  have l : out.length = out'.length := by simpa using congrArg List.length e
  apply List.ext_getElem l
  intro i h1 h2
  apply inj _ (h.mem (List.getElem_mem h1)) _ (h'.mem (List.getElem_mem h2))
  have := congrArg (fun l => l[i]?) e
  simpa [h1, h2] using this

end TopK

theorem countP_all {p : α → Bool} : ∀ {l : List α}, l.length ≤ l.countP p → ∀ a ∈ l, p a
  | [], _, a, h => by simp at h
  | x :: l, hl, a, h => by
      have hc := List.countP_le_length (p := p) (l := l)
      rw [List.countP_cons] at hl
      simp only [List.length_cons] at hl
      have hx : p x := by
        by_cases hx : p x
        · exact hx
        · simp [hx] at hl; omega
      rcases List.mem_cons.1 h with rfl | h
      · exact hx
      · exact countP_all (by simp [hx] at hl; omega) a h

/-- Sharded search: a global top-k over per-shard top-k lists is a top-k of all rows. -/
theorem topK_of_shards {s : α → Int} {k : Nat} (shards : List (List α × List α)) {out : List α}
    (hs : ∀ p ∈ shards, TopK s k p.1 p.2) (h : TopK s k (shards.flatMap (·.2)) out) :
    TopK s k (shards.flatMap (·.1)) out := by
  -- everything dropped by a shard is beaten by k rows of that shard
  have key : ∃ rest, (shards.flatMap (·.2) ++ rest).Perm (shards.flatMap (·.1)) ∧
      (∀ b ∈ rest, k ≤ (shards.flatMap (·.2)).countP fun a => decide (s b ≤ s a)) := by
    clear h
    induction shards with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons p ps ih =>
      obtain ⟨r1, hp1, hb1⟩ := ih fun q hq => hs q (by simp [hq])
      have hp := hs p (by simp)
      obtain ⟨r0, hp0, hb0⟩ := hp.split
      refine ⟨r0 ++ r1, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        have e : (p.2 ++ ps.flatMap (·.2) ++ (r0 ++ r1)).Perm
            ((p.2 ++ r0) ++ (ps.flatMap (·.2) ++ r1)) := by
          simp only [List.append_assoc]
          apply List.Perm.append_left
          simp only [← List.append_assoc]
          exact (List.perm_append_comm).append_right _
        exact e.trans (hp0.append hp1)
      · intro b hb
        simp only [List.flatMap_cons, List.countP_append]
        rcases List.mem_append.1 hb with hb | hb
        · have hlen := hp.length
          have hl2 := hp0.length_eq
          have : 0 < r0.length := List.length_pos_of_mem hb
          simp only [List.length_append] at hl2
          have : p.2.countP (fun a => decide (s b ≤ s a)) = p.2.length :=
            List.countP_eq_length.2 fun a ha => by simpa using hb0 a ha b hb
          omega
        · have := hb1 b hb; omega
  obtain ⟨rest, hp, hb⟩ := key
  obtain ⟨r, hr, hbr⟩ := h.split
  refine TopK.of_split (rest := r ++ rest) ?_ ?_ h.sorted ?_
  · rw [← List.append_assoc]; exact (hr.append_right _).trans hp
  · intro a ha b hb'
    rcases List.mem_append.1 hb' with h1 | h1
    · exact hbr a ha b h1
    · have hk := hb b h1
      rw [← hr.countP_eq, List.countP_append] at hk
      rcases Int.lt_or_le (s a) (s b) with hlt | hle
      · exfalso
        have h0 : r.countP (fun a => decide (s b ≤ s a)) = 0 := by
          rw [List.countP_eq_zero]
          intro c hc; have := hbr a ha c hc; simp; omega
        have hl := h.length
        have := countP_all (l := out) (p := fun a => decide (s b ≤ s a)) (by omega) a ha
        simp at this; omega
      · exact hle
  · have h1 := h.length
    have h2 := hp.length_eq
    have h3 := hr.length_eq
    simp only [List.length_append] at h2 h3
    by_cases hr0 : rest = []
    · subst hr0; simp only [List.length_nil] at h2; omega
    · obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hr0
      have hk := Nat.le_trans (hb b hb') List.countP_le_length
      rw [h1, ← h2, Nat.min_eq_left hk, Nat.min_eq_left (Nat.le_add_right_of_le hk)]

/-! ## Keep-first deduplication -/

/-- `HashSet::insert` inside `retain`: keep the first item for each key. -/
def dedupBy [DecidableEq κ] (key : α → κ) : List κ → List α → List α
  | _, [] => []
  | seen, x :: xs =>
    if key x ∈ seen then dedupBy key seen xs else x :: dedupBy key (key x :: seen) xs

section Dedup
variable [DecidableEq κ] (key : α → κ)

theorem dedupBy_sublist : ∀ (seen : List κ) (xs : List α), (dedupBy key seen xs).Sublist xs
  | _, [] => by simp [dedupBy]
  | seen, x :: xs => by
      unfold dedupBy
      split
      · exact (dedupBy_sublist seen xs).cons _
      · exact (dedupBy_sublist _ xs).cons_cons _

theorem dedupBy_keys (seen : List κ) (xs : List α) (k : κ) :
    k ∈ (dedupBy key seen xs).map key ↔ k ∈ xs.map key ∧ k ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupBy]
  | cons x xs ih =>
    unfold dedupBy
    split <;> simp only [List.map_cons, List.mem_cons, ih] <;> grind

theorem dedupBy_nodup (seen : List κ) (xs : List α) : ((dedupBy key seen xs).map key).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupBy]
  | cons x xs ih =>
    unfold dedupBy
    split
    · exact ih seen
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun h => ((dedupBy_keys key _ xs _).1 h).2 (by simp), ih _⟩

/-- On a list sorted by recency, keep-first keeps the most recent item for each key. -/
theorem dedupBy_newest {s : α → Int} {xs : List α} (hs : xs.Pairwise fun a b => s b ≤ s a)
    (seen : List κ) {a b : α} (ha : a ∈ dedupBy key seen xs) (hb : b ∈ xs) (e : key a = key b) :
    s b ≤ s a := by
  induction xs generalizing seen with
  | nil => simp at hb
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    unfold dedupBy at ha
    split at ha
    · rename_i hx
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd (e ▸ hx) ((dedupBy_keys key seen xs _).1 (List.mem_map_of_mem ha)).2
      · exact ih hs.2 _ ha hb
    · rcases List.mem_cons.1 ha with rfl | ha
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact Int.le_refl _
        · exact hs.1 b hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd (by simp [e]) ((dedupBy_keys key _ xs _).1 (List.mem_map_of_mem ha)).2
        · exact ih hs.2 _ ha hb
end Dedup

/-! ## Round-robin merges -/

/-- `interleave_by_post_id` (simclusters_source.rs). The active queue holds seed lists: an unseen
head is emitted and its seed goes to the back, a repeated head is skipped and its seed retried. -/
def queueMerge [DecidableEq κ] (key : α → κ) : List (List α) → List κ → List α
  | [], _ => []
  | [] :: qs, seen => queueMerge key qs seen
  | (x :: xs) :: qs, seen =>
    if key x ∈ seen then
      match xs with
      | [] => queueMerge key qs seen
      | y :: ys => queueMerge key ((y :: ys) :: qs) seen
    else
      match xs with
      | [] => x :: queueMerge key qs (key x :: seen)
      | y :: ys => x :: queueMerge key (qs ++ [y :: ys]) (key x :: seen)
termination_by qs _ => (qs.map List.length).sum + qs.length
decreasing_by all_goals simp_wf; all_goals try omega
              all_goals simp [List.sum_append]; omega

section Merge
variable [DecidableEq κ] (key : α → κ)

@[simp] theorem queueMerge_nil (seen : List κ) : queueMerge key [] seen = [] := by
  rw [queueMerge]

@[simp] theorem queueMerge_nil_cons (qs : List (List α)) (seen : List κ) :
    queueMerge key ([] :: qs) seen = queueMerge key qs seen := by rw [queueMerge]

/-- Exhausted seeds never affect the result, so the emptiness tests are only an optimization. -/
theorem queueMerge_filter (qs : List (List α)) (seen : List κ) :
    queueMerge key qs seen = queueMerge key (qs.filter fun q => !q.isEmpty) seen := by
  fun_induction queueMerge key qs seen with
  | case1 => simp
  | case2 seen qs ih => simpa using ih
  | case3 seen x qs hx ih => simp only [List.isEmpty_cons, Bool.not_false, List.filter_cons_of_pos]; rw [queueMerge]; simpa [hx] using ih
  | case4 seen x qs hx y ys ih => simp only [List.isEmpty_cons, Bool.not_false, List.filter_cons_of_pos] at ih ⊢; rw [queueMerge]; simpa [hx] using ih
  | case5 seen x qs hx ih => simp only [List.isEmpty_cons, Bool.not_false, List.filter_cons_of_pos]; rw [queueMerge]; simpa [hx] using ih
  | case6 seen x qs hx y ys ih => simp only [List.isEmpty_cons, Bool.not_false, List.filter_cons_of_pos]; rw [queueMerge]; simpa [hx] using ih

theorem queueMerge_congr {ps qs : List (List α)} (seen : List κ)
    (h : ps.filter (fun q => !q.isEmpty) = qs.filter fun q => !q.isEmpty) :
    queueMerge key ps seen = queueMerge key qs seen := by
  rw [queueMerge_filter, h, ← queueMerge_filter]

theorem queueMerge_skip (x : α) (xs : List α) (qs : List (List α)) (seen : List κ)
    (h : key x ∈ seen) : queueMerge key ((x :: xs) :: qs) seen = queueMerge key (xs :: qs) seen := by
  cases xs with
  | nil => rw [queueMerge.eq_3]; simp [h]
  | cons y ys => rw [queueMerge.eq_4]; simp [h]

theorem queueMerge_emit (x : α) (xs : List α) (qs : List (List α)) (seen : List κ)
    (h : key x ∉ seen) :
    queueMerge key ((x :: xs) :: qs) seen = x :: queueMerge key (qs ++ [xs]) (key x :: seen) := by
  cases xs with
  | nil =>
    rw [queueMerge.eq_3, ite_eq_right h, queueMerge_congr key _ (ps := qs) (qs := qs ++ [[]]) (by simp)]
  | cons y ys => rw [queueMerge.eq_4, ite_eq_right h]

/-- A merge returns exactly the not-yet-seen keys of its inputs, whatever the queue order. -/
theorem queueMerge_keys (qs : List (List α)) (seen : List κ) (k : κ) :
    k ∈ (queueMerge key qs seen).map key ↔ k ∈ qs.flatten.map key ∧ k ∉ seen := by
  fun_induction queueMerge key qs seen with
  | case1 => simp
  | case2 seen qs ih => simpa using ih
  | case3 seen x qs hx ih => rw [ih]; simp; grind
  | case4 seen x qs hx y ys ih => rw [ih]; simp; grind
  | case5 seen x qs hx ih => simp only [List.map_cons, List.mem_cons, ih]; simp; grind
  | case6 seen x qs hx y ys ih => simp only [List.map_cons, List.mem_cons, ih]; simp; grind

theorem queueMerge_mem {qs : List (List α)} {seen : List κ} {a : α}
    (h : a ∈ queueMerge key qs seen) : ∃ q ∈ qs, a ∈ q := by
  revert h
  fun_induction queueMerge key qs seen with
  | case1 => simp
  | case2 seen qs ih => simpa using ih
  | case3 seen x qs hx ih => intro h; have := ih h; grind
  | case4 seen x qs hx y ys ih => intro h; have := ih h; grind
  | case5 seen x qs hx ih =>
    intro h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨q, h1, h2⟩ := ih h; exact ⟨q, List.mem_cons_of_mem _ h1, h2⟩
  | case6 seen x qs hx y ys ih =>
    intro h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨q, h1, h2⟩ := ih h
      rcases List.mem_append.1 h1 with h1 | h1
      · exact ⟨q, List.mem_cons_of_mem _ h1, h2⟩
      · rw [List.mem_singleton] at h1; subst h1
        exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ h2⟩

theorem queueMerge_nodup (qs : List (List α)) (seen : List κ) :
    ((queueMerge key qs seen).map key).Nodup := by
  fun_induction queueMerge key qs seen with
  | case1 => simp
  | case2 seen qs ih => exact ih
  | case3 seen x qs hx ih => exact ih
  | case4 seen x qs hx y ys ih => exact ih
  | case5 seen x qs hx ih =>
    exact List.nodup_cons.2 ⟨fun h => ((queueMerge_keys key _ _ _).1 h).2 (by simp), ih⟩
  | case6 seen x qs hx y ys ih =>
    exact List.nodup_cons.2 ⟨fun h => ((queueMerge_keys key _ _ _).1 h).2 (by simp), ih⟩

/-- `interleave` (index.rs:230): one pass over the seeds. Each seed skips candidates that were
already emitted and contributes at most one, until `room` results have been written. -/
def roundPass : List (List α) → List κ → Nat → List α × List (List α) × List κ
  | [], seen, _ => ([], [], seen)
  | qs, seen, 0 => ([], qs, seen)
  | q :: qs, seen, room + 1 =>
    match q.dropWhile fun x => decide (key x ∈ seen) with
    | [] => ((roundPass qs seen (room + 1)).1, [] :: (roundPass qs seen (room + 1)).2.1,
        (roundPass qs seen (room + 1)).2.2)
    | x :: xs => (x :: (roundPass qs (key x :: seen) room).1,
        xs :: (roundPass qs (key x :: seen) room).2.1, (roundPass qs (key x :: seen) room).2.2)

def roundMerge (qs : List (List α)) (seen : List κ) (room : Nat) : List α :=
  if room = 0 then [] else
    if (roundPass key qs seen room).1 = [] then [] else
      (roundPass key qs seen room).1 ++ roundMerge (roundPass key qs seen room).2.1
        (roundPass key qs seen room).2.2 (room - (roundPass key qs seen room).1.length)
termination_by room
decreasing_by
  have : 0 < (roundPass key qs seen room).1.length := List.length_pos_iff.2 ‹_›
  omega

theorem queueMerge_dropWhile (q : List α) (qs : List (List α)) (seen : List κ) :
    queueMerge key (q :: qs) seen =
      queueMerge key ((q.dropWhile fun x => decide (key x ∈ seen)) :: qs) seen := by
  induction q with
  | nil => simp
  | cons x xs ih =>
    by_cases h : key x ∈ seen
    · rw [queueMerge_skip key x xs qs seen h, ih]; simp [h]
    · simp [h]

theorem roundPass_length (qs : List (List α)) (seen : List κ) (room : Nat) :
    (roundPass key qs seen room).1.length ≤ room := by
  fun_induction roundPass key qs seen room <;> simp_all

theorem roundPass_queue (qs done : List (List α)) (seen : List κ) (room : Nat) :
    (queueMerge key (qs ++ done) seen).take room =
      (roundPass key qs seen room).1 ++
        (queueMerge key (done ++ (roundPass key qs seen room).2.1)
          (roundPass key qs seen room).2.2).take (room - (roundPass key qs seen room).1.length) := by
  fun_induction roundPass key qs seen room generalizing done with
  | case1 => simp
  | case2 => simp
  | case3 q qs seen room h ih =>
    rw [List.cons_append, queueMerge_dropWhile, h]
    simp only
    rw [show queueMerge key ([] :: (qs ++ done)) seen = queueMerge key (qs ++ done) seen by
      rw [queueMerge]]
    rw [ih done]
    congr 2
    exact queueMerge_congr key _ (by simp)
  | case4 q qs seen room x xs h ih =>
    rw [List.cons_append, queueMerge_dropWhile, h]
    have hx : key x ∉ seen := by
      have := List.head?_dropWhile_not (fun x => decide (key x ∈ seen)) q
      rw [h] at this; simpa using this
    rw [queueMerge_emit key x xs _ seen hx, List.append_assoc]
    simp only [List.take_succ_cons, List.cons_append, List.length_cons]
    rw [ih (done ++ [xs])]
    simp

theorem roundPass_nil {qs : List (List α)} {seen : List κ} {room : Nat} (h0 : room ≠ 0)
    (h : (roundPass key qs seen room).1 = []) : queueMerge key qs seen = [] := by
  have hq := roundPass_queue key qs [] seen room
  fun_induction roundPass key qs seen room with
  | case1 => simp
  | case2 => omega
  | case3 q qs seen room hd ih =>
    rw [queueMerge_dropWhile, hd, queueMerge_nil_cons]
    exact ih h0 h (roundPass_queue key qs [] seen (room + 1))
  | case4 => simp at h

/-- The SID round loop and the SimClusters rotating queue are the same merge: stopping the rounds
at `max_results` gives the first `max_results` items of the queue's output. -/
theorem roundMerge_eq_queueMerge (qs : List (List α)) (seen : List κ) (room : Nat) :
    roundMerge key qs seen room = (queueMerge key qs seen).take room := by
  fun_induction roundMerge key qs seen room with
  | case1 => simp
  | case2 qs seen room h0 h => simp [roundPass_nil key h0 h]
  | case3 qs seen room h0 h ih =>
    have hq := roundPass_queue key qs [] seen room
    simp only [List.append_nil, List.nil_append] at hq
    rw [hq, ih]
end Merge

end Generic
/-! ## Semantic-ID index (phoenix/crates/serving/xai-recsys-sid-retrieval/src/index.rs) -/
namespace Sid

/-- `SID_LEVELS` -/
def levels : Nat := 6
def validCode (c : Int) : Bool := decide (0 ≤ c ∧ c ≤ 255)

/-- The byte-packing fold (index.rs:51-61). `(key << 8) | code` is `key * 256 + code` for a byte. -/
def pack (codes : List Nat) : Nat := codes.foldl (fun k c => k * 256 + c) 0

def packFull (codes : List Int) : Option Nat :=
  if codes.length = levels ∧ codes.all validCode then some (pack (codes.map Int.toNat)) else none

/-- Leading valid codes, then zeros; also returns how many codes were valid (index.rs:63-85). -/
def seedKey (codes : List Int) : Option (Nat × Nat) :=
  let v := (codes.take levels).takeWhile validCode
  if v.length = 0 then none
  else some (pack (v.map Int.toNat ++ List.replicate (levels - v.length) 0), v.length)

/-- Two packed keys agree on their first `d` codes. -/
def shares (a b d : Nat) : Bool := a / 256 ^ (levels - d) == b / 256 ^ (levels - d)

/-- `prefix_range` (index.rs:97-101) selects exactly the keys that agree on `d` codes. -/
theorem prefix_range (k key d : Nat) :
    let w := 256 ^ (levels - d)
    let lo := key / w * w
    (lo ≤ k ∧ k < lo + w) ↔ shares k key d := by
  intro w lo
  have hw : 0 < w := Nat.pow_pos (by decide)
  simp only [shares, beq_iff_eq]
  show _ ↔ k / w = key / w
  constructor
  · rintro ⟨h1, h2⟩
    apply Nat.div_eq_of_lt_le h1
    rw [Nat.succ_mul]; exact h2
  · intro h
    have := Nat.div_add_mod k w
    have := Nat.mod_lt k hw
    have e : lo = w * (k / w) := by rw [h, Nat.mul_comm]
    omega

theorem pack_append (xs ys : List Nat) : pack (xs ++ ys) = pack xs * 256 ^ ys.length + pack ys := by
  have gen : ∀ (ys : List Nat) (a : Nat),
      ys.foldl (fun k c => k * 256 + c) a = a * 256 ^ ys.length + pack ys := by
    intro ys
    induction ys with
    | nil => simp [pack]
    | cons y ys ih =>
      intro a
      simp only [pack, List.foldl_cons, List.length_cons]
      rw [ih, ih (0 * 256 + y), Nat.pow_succ]
      grind
  rw [pack, List.foldl_append, gen]; rfl

theorem pack_lt : ∀ (ys : List Nat), (∀ c ∈ ys, c < 256) → pack ys < 256 ^ ys.length := by
  intro ys
  induction ys with
  | nil => simp [pack]
  | cons y ys ih =>
    intro h
    have h1 := ih fun c hc => h c (by simp [hc])
    have h2 := h y (by simp)
    have e : pack (y :: ys) = y * 256 ^ ys.length + pack ys := by
      have := pack_append [y] ys; simpa [pack] using this
    rw [e, List.length_cons, Nat.pow_succ]
    have : (y + 1) * 256 ^ ys.length ≤ 256 * 256 ^ ys.length := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at this
    omega

theorem pack_inj : ∀ (xs ys : List Nat), xs.length = ys.length → (∀ c ∈ xs, c < 256) →
    (∀ c ∈ ys, c < 256) → pack xs = pack ys → xs = ys := by
  intro xs
  induction xs with
  | nil => intro ys h; simp at h; simp [List.eq_nil_of_length_eq_zero h.symm]
  | cons x xs ih =>
    intro ys hl hx hy e
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have ex : pack (x :: xs) = x * 256 ^ xs.length + pack xs := by
        have := pack_append [x] xs; simpa [pack] using this
      have ey : pack (y :: ys) = y * 256 ^ xs.length + pack ys := by
        have := pack_append [y] ys; rw [hl]; simpa [pack] using this
      have lx := pack_lt xs fun c hc => hx c (by simp [hc])
      have ly := pack_lt ys fun c hc => hy c (by simp [hc])
      rw [← hl] at ly
      rw [ex, ey] at e
      have hp : 0 < 256 ^ xs.length := Nat.pow_pos (by decide)
      have hd : x = y := by
        have := congrArg (· / 256 ^ xs.length) e
        simpa [Nat.mul_add_div, Nat.mul_comm _ (256 ^ xs.length), Nat.div_eq_of_lt lx,
          Nat.div_eq_of_lt ly, hp] using this
      subst hd
      rw [ih ys hl (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc])) (by omega)]

theorem pack_div (a : List Nat) (d : Nat) (h : ∀ c ∈ a, c < 256) :
    pack a / 256 ^ (a.length - d) = pack (a.take d) := by
  have e := pack_append (a.take d) (a.drop d)
  rw [List.take_append_drop, List.length_drop] at e
  have hl := pack_lt (a.drop d) fun c hc => h c (List.mem_of_mem_drop hc)
  rw [List.length_drop] at hl
  rw [e, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hl]; simp

/-- Key arithmetic means what the names say: the first `d` codes are equal. -/
theorem shares_iff_codes (a b : List Nat) (d : Nat) (ha : a.length = levels)
    (hb : b.length = levels) (va : ∀ c ∈ a, c < 256) (vb : ∀ c ∈ b, c < 256) :
    shares (pack a) (pack b) d ↔ a.take d = b.take d := by
  have h1 := pack_div a d va
  have h2 := pack_div b d vb
  rw [ha] at h1; rw [hb] at h2
  simp only [shares, beq_iff_eq, h1, h2]
  constructor
  · intro h
    exact pack_inj _ _ (by simp [ha, hb]) (fun c hc => va c (List.mem_of_mem_take hc))
      (fun c hc => vb c (List.mem_of_mem_take hc)) h
  · intro h; rw [h]

/-- Sharing more codes implies sharing fewer. -/
theorem shares_mono {a b d e : Nat} (h : e ≤ d) (hs : shares a b d) : shares a b e := by
  simp only [shares, beq_iff_eq] at hs ⊢
  have : 256 ^ (levels - e) = 256 ^ (levels - d) * 256 ^ ((levels - e) - (levels - d)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [this, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hs]

/-- Zero padding of a partly missing seed SID is never consulted: within the seed's valid depth
a match is a match of real codes. -/
theorem seedKey_sound {codes : List Int} {key v : Nat} (h : seedKey codes = some (key, v))
    (post : List Nat) (hp : post.length = levels) (vp : ∀ c ∈ post, c < 256) {d : Nat} (hd : d ≤ v) :
    v ≤ levels ∧ (∀ c ∈ codes.take v, validCode c) ∧
    (shares (pack post) key d ↔ post.take d = (codes.take d).map Int.toNat) := by
  unfold seedKey at h
  simp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    generalize ht : (codes.take levels).takeWhile validCode = t at *
    have hpre : t <+: codes.take levels := ht ▸ List.takeWhile_prefix _
    have hlen : t.length ≤ levels := Nat.le_trans hpre.length_le (by simp; omega)
    have hpre' : t = codes.take t.length := by
      have := List.prefix_iff_eq_take.1 (hpre.trans (List.take_prefix ..)); exact this
    have hv : ∀ c ∈ t, validCode c := by
      intro c hc; rw [← ht] at hc
      exact List.all_eq_true.1 (List.all_takeWhile (p := validCode)) c hc
    refine ⟨hlen, by rw [← hpre']; exact hv, ?_⟩
    rw [shares_iff_codes _ _ _ hp (by simp; omega) vp]
    · rw [List.take_append_of_le_length (by simpa using hd)]
      have : t.take d = codes.take d := by
        rw [hpre', List.take_take, Nat.min_eq_left hd]
      rw [← List.map_take, this]
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        have := hv i hi; simp [validCode] at this; omega
      · simp at hc; omega

structure Entry where
  key : Nat
  id : Nat
  author : Nat := 0
deriving DecidableEq, Repr

/-- `partition_point(|p| p.key < x)` on the key-sorted table. -/
def below (ix : List Entry) (x : Nat) : Nat := (ix.takeWhile fun p => decide (p.key < x)).length

theorem below_split {ix : List Entry} (h : ix.Pairwise fun a b => a.key ≤ b.key) (x : Nat) :
    ix.take (below ix x) = ix.filter (fun p => decide (p.key < x)) ∧
    ix.drop (below ix x) = ix.filter (fun p => decide (x ≤ p.key)) := by
  induction ix with
  | nil => simp [below]
  | cons p ix ih =>
    rw [List.pairwise_cons] at h
    by_cases hp : p.key < x
    · have := ih h.2
      simp only [below, List.takeWhile_cons, hp, decide_true, ite_true, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons, List.filter_cons] at this ⊢
      simp only [this.1, this.2, true_and]
      rw [ite_eq_right (by simp; omega)]
    · have h1 : ∀ q ∈ ix, x ≤ q.key := fun q hq => by have := h.1 q hq; omega
      simp only [below, List.takeWhile_cons, hp, decide_false, Bool.false_eq_true, ite_false,
        List.length_nil, List.take_zero, List.drop_zero, List.filter_cons]
      refine ⟨(List.filter_eq_nil_iff.2 fun q hq => by have := h1 q hq; simp; omega).symm, ?_⟩
      rw [ite_eq_left (by simp; omega), List.filter_eq_self.2 fun q hq => by simpa using h1 q hq]

theorem below_eq_length {ix : List Entry} (h : ix.Pairwise fun a b => a.key ≤ b.key) (x : Nat) :
    below ix x = (ix.filter fun p => decide (p.key < x)).length := by
  have : below ix x ≤ ix.length := (List.takeWhile_sublist _).length_le
  rw [← (below_split h x).1, List.length_take, Nat.min_eq_left this]

/-- The two binary searches in `key_range` (index.rs:138-142) cut out exactly the wanted keys. -/
theorem key_range {ix : List Entry} (h : ix.Pairwise fun a b => a.key ≤ b.key) {lo hi : Nat}
    (hl : lo ≤ hi) : (ix.drop (below ix lo)).take (below ix hi - below ix lo) =
      ix.filter fun p => decide (lo ≤ p.key ∧ p.key < hi) := by
  have hf : (ix.filter fun p => decide (p.key < hi)).Pairwise fun a b => a.key ≤ b.key :=
    h.sublist List.filter_sublist
  have e : below ix lo = below (ix.filter fun p => decide (p.key < hi)) lo := by
    rw [below_eq_length h, below_eq_length hf, List.filter_filter]
    congr 2; funext p
    rw [← Bool.decide_and, decide_eq_decide]; omega
  rw [← List.drop_take, (below_split h hi).1, e, (below_split hf lo).2, List.filter_filter]
  simp only [Bool.decide_and]

/-- `by_key[start..inner_start]` followed by `by_key[inner_end..end]` (index.rs:167-172): the
outer range without the range already consumed at the deeper level. -/
theorem key_range_ring {ix : List Entry} (h : ix.Pairwise fun a b => a.key ≤ b.key)
    {lo ilo ihi hi : Nat} (h1 : lo ≤ ilo) (h2 : ilo ≤ ihi) (h3 : ihi ≤ hi) :
    (ix.drop (below ix lo)).take (below ix ilo - below ix lo) ++
      (ix.drop (below ix ihi)).take (below ix hi - below ix ihi) =
    ix.filter fun p => decide ((lo ≤ p.key ∧ p.key < hi) ∧ ¬(ilo ≤ p.key ∧ p.key < ihi)) := by
  rw [key_range h h1, key_range h h3]
  have hs := List.take_append_drop (below ix ilo) ix
  rw [(below_split h ilo).1, (below_split h ilo).2] at hs
  conv => rhs; rw [← hs]
  rw [List.filter_append, List.filter_filter, List.filter_filter]
  congr 1 <;> congr 1 <;> funext p <;>
    rw [← Bool.decide_and, decide_eq_decide] <;> omega

/-- Posts whose deepest shared prefix, capped at `top`, is `d`, best (newest ID) first. -/
def level (ix : List Entry) (key top : Nat) (excluded : List Nat) (d : Nat) : List Entry :=
  ix.filter fun p => shares p.key key d && !(decide (d < top) && shares p.key key (d + 1)) &&
    !excluded.contains p.id

/-- `retrieve_for_seed` (index.rs:144-201), scanning depths `min + n - 1` down to `min`. The
range arithmetic is `prefix_range` and `key_range_ring`; IDs are unique, so by `TopK.unique` the
`select_nth_unstable` plus sort returns this `topK`. -/
def seedLoop (ix : List Entry) (key top : Nat) (excluded : List Nat) (min : Nat) :
    Nat → Nat → List (Nat × Entry)
  | 0, _ => []
  | n + 1, room =>
    if room = 0 then [] else
      let got := topK (fun p => (p.id : Int)) room (level ix key top excluded (min + n))
      got.map (fun p => (min + n, p)) ++ seedLoop ix key top excluded min n (room - got.length)

def retrieveForSeed (ix : List Entry) (key valid : Nat) (excluded : List Nat)
    (min max perSeed : Nat) : List (Nat × Entry) :=
  let top := Nat.min max valid
  if min = 0 ∨ top < min then [] else seedLoop ix key top excluded min (top + 1 - min) perSeed

/-- The full ranked list a seed's quota truncates. -/
def ladder (ix : List Entry) (key top : Nat) (excluded : List Nat) (min : Nat) :
    Nat → List (Nat × Entry)
  | 0 => []
  | n + 1 => (topK (fun p => (p.id : Int)) ix.length (level ix key top excluded (min + n))).map
      (fun p => (min + n, p)) ++ ladder ix key top excluded min n

theorem seedLoop_eq (ix : List Entry) (key top : Nat) (excluded : List Nat) (min : Nat) :
    ∀ n room, seedLoop ix key top excluded min n room =
      (ladder ix key top excluded min n).take room
  | 0, room => by simp [seedLoop, ladder]
  | n + 1, room => by
    unfold seedLoop ladder
    split
    · simp_all
    · simp only
      rw [seedLoop_eq ix key top excluded min n, List.take_append, ← List.map_take]
      have hl : (level ix key top excluded (min + n)).length ≤ ix.length := List.length_filter_le ..
      generalize level ix key top excluded (min + n) = L at *
      have e : topK (fun p : Entry => (p.id : Int)) ix.length L =
          L.mergeSort fun a b => decide ((b.id : Int) ≤ a.id) := by
        rw [topK, List.take_of_length_le (by simpa using hl)]
      rw [e, (topK_spec _ room L).length]
      congr 2
      simp; omega

/-- Exactly the eligible posts, each tagged with its true shared depth (capped at `top`). -/
theorem mem_ladder {ix : List Entry} {key top : Nat} {excluded : List Nat} {min n d : Nat}
    {p : Entry} : (d, p) ∈ ladder ix key top excluded min n ↔
      p ∈ ix ∧ p.id ∉ excluded ∧ min ≤ d ∧ d < min + n ∧ shares p.key key d ∧
      (d < top → ¬shares p.key key (d + 1)) := by
  induction n with
  | zero => simp [ladder]; omega
  | succ n ih =>
    have hl : ∀ q, q ∈ topK (fun p : Entry => (p.id : Int)) ix.length
        (level ix key top excluded (min + n)) ↔ q ∈ level ix key top excluded (min + n) := by
      intro q
      have h : (level ix key top excluded (min + n)).length ≤ ix.length := List.length_filter_le ..
      rw [topK, List.take_of_length_le (by simpa using h), List.mem_mergeSort]
    simp only [ladder, List.mem_append, List.mem_map, hl, ih, Prod.mk.injEq]
    simp only [level, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      List.contains_eq_mem]
    constructor
    · rintro (⟨q, ⟨hq, ⟨h1, h2⟩, h3⟩, rfl, rfl⟩ | h)
      · refine ⟨hq, by simpa using h3, by omega, by omega, h1, fun h => ?_⟩
        rcases h2 with h2 | h2
        · exact absurd h h2
        · simp [h2]
      · exact ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      by_cases hd : d = min + n
      · subst hd
        refine .inl ⟨p, ⟨h1, ⟨h5, ?_⟩, by simpa using h2⟩, rfl, rfl⟩
        by_cases ht : min + n < top
        · exact .inr (by simpa using h6 ht)
        · exact .inl ht
      · exact .inr ⟨h1, h2, h3, by omega, h5, h6⟩

/-- Deeper matches first, then newer post IDs, with no post repeated. -/
theorem ladder_sorted {ix : List Entry} (hid : (ix.map Entry.id).Nodup) (key top : Nat)
    (excluded : List Nat) (min n : Nat) (hn : min + n ≤ top + 1) :
    (ladder ix key top excluded min n).Pairwise
      (fun a b => (b.1 < a.1 ∨ b.1 = a.1 ∧ b.2.id < a.2.id) ∧ a.2.id ≠ b.2.id) := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    unfold ladder
    rw [List.pairwise_append]
    refine ⟨?_, ih (by omega), ?_⟩
    · rw [List.pairwise_map]
      have hs := (topK_spec (fun p : Entry => (p.id : Int)) ix.length
        (level ix key top excluded (min + n)))
      have hn : ((level ix key top excluded (min + n)).map Entry.id).Nodup :=
        hid.sublist (List.filter_sublist.map _)
      obtain ⟨ys, hp, hs, e⟩ := hs
      rw [e]
      have hd : (ys.take ix.length).Pairwise fun a b => a.id ≠ b.id := by
        have : (ys.map Entry.id).Nodup := (hp.map _).nodup_iff.2 hn
        exact (List.pairwise_map.1 this).sublist (List.take_sublist ..)
      exact ((hs.sublist (List.take_sublist ..)).and hd).imp (by
        intro a b h; 
        have h1 : (b.id : Int) ≤ a.id := h.1
        have h2 : a.id ≠ b.id := h.2
        exact ⟨.inr ⟨rfl, by show b.id < a.id; omega⟩, h2⟩)
    · intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      have hp := (topK_spec _ _ _).mem hp
      simp only [level, List.mem_filter, Bool.and_eq_true] at hp
      obtain ⟨d, q⟩ := b
      obtain ⟨hq, -, h1, h2, h3, h4⟩ := mem_ladder.1 hb
      refine ⟨.inl h2, fun heq => ?_⟩
      have : p = q := by
        have := List.pairwise_iff_getElem.1 (List.pairwise_map.1 hid)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp.1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd heq (this i j hi hj h)
        · subst h; rfl
        · exact absurd heq.symm (this j i hj hi h)
      subst this
      exact h4 (by omega) (shares_mono (by omega) hp.2.1.1)

/-- Per-seed contract: a quota-sized prefix of the ranked eligible posts. Every result shares
exactly the reported number of codes, is not itself a seed, and any eligible post left out ranks
below everything returned, which can only happen when the quota is full. -/
theorem retrieveForSeed_spec {ix : List Entry} (hid : (ix.map Entry.id).Nodup) (key valid : Nat)
    (excluded : List Nat) {min max : Nat} (perSeed : Nat) (hm : 0 < min) :
    let out := retrieveForSeed ix key valid excluded min max perSeed
    out.length ≤ perSeed ∧ (out.map (·.2.id)).Nodup ∧
    (∀ d p, (d, p) ∈ out → p ∈ ix ∧ p.id ∉ excluded ∧ min ≤ d ∧ d ≤ max ∧ d ≤ valid ∧
      shares p.key key d ∧ (d < Nat.min max valid → ¬shares p.key key (d + 1))) ∧
    (∀ p ∈ ix, p.id ∉ excluded → min ≤ Nat.min max valid → shares p.key key min →
      p.id ∉ out.map (·.2.id) → out.length = perSeed ∧ ∀ q ∈ out, ∃ d, shares p.key key d ∧
        (d < q.1 ∨ d = q.1 ∧ p.id < q.2.id)) := by
  intro out
  have hmn : Nat.min max valid ≤ max ∧ Nat.min max valid ≤ valid :=
    ⟨Nat.min_le_left .., Nat.min_le_right ..⟩
  by_cases ht : Nat.min max valid < min
  · have : out = [] := by simp [out, retrieveForSeed, ht]
    rw [this]; simp; intros; omega
  · have e : out = (ladder ix key (Nat.min max valid) excluded min
        (Nat.min max valid + 1 - min)).take perSeed := by
      simp only [out, retrieveForSeed]
      rw [ite_eq_right (by omega), seedLoop_eq]
    generalize Nat.min max valid = top at *
    have hs := ladder_sorted hid key top excluded min (top + 1 - min) (by omega)
    refine ⟨by rw [e]; simp; omega, ?_, ?_, ?_⟩
    · rw [e]
      apply List.pairwise_map.2
      exact (hs.sublist (List.take_sublist ..)).imp fun h => h.2
    · intro d p h
      rw [e] at h
      have := mem_ladder.1 (List.mem_of_mem_take h)
      exact ⟨this.1, this.2.1, this.2.2.1, by omega, by omega, this.2.2.2.2⟩
    · intro p hp hx hmt hsh hout
      -- the deepest depth at which `p` still matches
      have best : ∀ n, n ≤ top - min → ∃ d, min ≤ d ∧ d ≤ min + n ∧ shares p.key key d ∧
          (d < min + n → ¬shares p.key key (d + 1)) := by
        intro n
        induction n with
        | zero => intro _; exact ⟨min, by omega, by omega, hsh, by omega⟩
        | succ n ih =>
          intro hn
          obtain ⟨d, h1, h2, h3, h4⟩ := ih (by omega)
          by_cases hh : shares p.key key (min + (n + 1))
          · exact ⟨_, by omega, by omega, hh, by omega⟩
          · refine ⟨d, h1, by omega, h3, fun _ => ?_⟩
            by_cases h5 : d < min + n
            · exact h4 h5
            · rw [show d + 1 = min + (n + 1) by omega]; exact hh
      obtain ⟨d, h1, h2, h3, h4⟩ := best (top - min) (by omega)
      have hl : (d, p) ∈ ladder ix key top excluded min (top + 1 - min) :=
        mem_ladder.2 ⟨hp, hx, h1, by omega, h3, fun h => h4 (by omega)⟩
      rw [← List.take_append_drop perSeed (ladder ..), List.mem_append, ← e] at hl
      rcases hl with hl | hl
      · exact absurd (List.mem_map_of_mem (f := fun x : Nat × Entry => x.2.id) hl) hout
      · refine ⟨?_, ?_⟩
        · have := List.length_pos_of_mem hl
          rw [e, List.length_take]; rw [List.length_drop] at this; omega
        · intro q hq
          rw [← List.take_append_drop perSeed (ladder ..), List.pairwise_append, ← e] at hs
          exact ⟨d, h3, (hs.2.2 q hq _ hl).1⟩

structure Hit where
  seed : Nat
  depth : Nat
  post : Entry
deriving DecidableEq, Repr

/-- `SidIndex::retrieve` (index.rs:203-215). A seed is `(post id, (key, valid depth))`. -/
def retrieve (ix : List Entry) (seeds : List (Nat × Nat × Nat)) (min max perSeed total : Nat) :
    List Hit :=
  roundMerge (fun h : Hit => h.post.id) (seeds.map fun s =>
    (retrieveForSeed ix s.2.1 s.2.2 (seeds.map (·.1)) min max perSeed).map fun x =>
      { seed := s.1, depth := x.1, post := x.2 }) [] total

/-- Whole-request contract: bounded, no repeated post, no seed returned as a recommendation, and
every hit really shares `depth ≥ min` leading codes with the seed it is credited to. -/
theorem retrieve_spec {ix : List Entry} (hid : (ix.map Entry.id).Nodup)
    (seeds : List (Nat × Nat × Nat)) {min max : Nat} (perSeed total : Nat) (hm : 0 < min) :
    let out := retrieve ix seeds min max perSeed total
    out.length ≤ total ∧ (out.map (·.post.id)).Nodup ∧
    ∀ h ∈ out, h.post ∈ ix ∧ h.post.id ∉ seeds.map (·.1) ∧ min ≤ h.depth ∧ h.depth ≤ max ∧
      ∃ s ∈ seeds, s.1 = h.seed ∧ h.depth ≤ s.2.2 ∧ shares h.post.key s.2.1 h.depth := by
  intro out
  have e : out = _ := roundMerge_eq_queueMerge _ _ _ _
  refine ⟨by rw [e]; simp; omega, ?_, ?_⟩
  · rw [e]
    exact (queueMerge_nodup _ _ _).sublist ((List.take_sublist ..).map _)
  · intro h hh
    rw [e] at hh
    obtain ⟨q, hq, hhq⟩ := queueMerge_mem _ (List.mem_of_mem_take hh)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hhq
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
      (retrieveForSeed_spec hid s.2.1 s.2.2 (seeds.map (·.1)) perSeed hm).2.2.1 x.1 x.2 hx
    exact ⟨h1, h2, h3, h4, s, hs, rfl, h5, h6⟩

/-- If the reply is not full, no per-seed candidate was lost to the merge. -/
theorem retrieve_complete (ix : List Entry) (seeds : List (Nat × Nat × Nat))
    (min max perSeed total : Nat)
    (hl : (retrieve ix seeds min max perSeed total).length < total)
    {s : Nat × Nat × Nat} (hs : s ∈ seeds) {x : Nat × Entry}
    (hx : x ∈ retrieveForSeed ix s.2.1 s.2.2 (seeds.map (·.1)) min max perSeed) :
    x.2.id ∈ (retrieve ix seeds min max perSeed total).map (·.post.id) := by
  unfold retrieve at hl ⊢
  rw [roundMerge_eq_queueMerge] at hl ⊢
  rw [List.length_take] at hl
  rw [List.take_of_length_le (by omega), queueMerge_keys]
  refine ⟨?_, by simp⟩
  simp only [List.mem_map, List.mem_flatten]
  exact ⟨{ seed := s.1, depth := x.1, post := x.2 },
    ⟨_, ⟨s, hs, rfl⟩, List.mem_map.2 ⟨x, hx, rfl⟩⟩, rfl⟩

/-- Request normalization (service.rs:51-65): 0 means "use the default". -/
def pick (value default : Nat) : Nat := if value = 0 then default else value
def clampDepths (reqMin reqMax defMin defMax : Nat) : Nat × Nat :=
  let lo := max 1 (min (pick reqMin defMin) levels)
  (lo, max lo (min (pick reqMax defMax) levels))

theorem clampDepths_ok (a b c d : Nat) :
    0 < (clampDepths a b c d).1 ∧ (clampDepths a b c d).1 ≤ (clampDepths a b c d).2 ∧
    (clampDepths a b c d).2 ≤ levels := by
  simp only [clampDepths, levels]; omega

/-- `lookup_sids` replies are matched to IDs by position (seed_sids.rs). A short reply leaves the
tail of the request unresolved; it never invents a seed that was not asked for. -/
theorem lookup_by_position {β : Type} (missing : List Nat) (reply : List β) :
    (missing.zip reply).length = min missing.length reply.length ∧
    ∀ x ∈ missing.zip reply, x.1 ∈ missing := by
  refine ⟨by simp, fun x h => (List.of_mem_zip h).1⟩
end Sid

/-! ## Thunder in-network store (thunder/posts/post_store.rs, thunder/thunder_service.rs) -/
namespace Thunder

/-- `CompactPost`. Zero-valued optional IDs are `none`, as in `to_opt`. -/
structure Post where
  id : Nat
  author : Nat
  created : Int := 0
  isReply : Bool := false
  isRetweet : Bool := false
  hasVideo : Bool := false
  replyTo : Option Nat := none
  replyUser : Option Nat := none
  source : Option Nat := none
  sourceUser : Option Nat := none
  conversation : Option Nat := none
deriving DecidableEq, Repr

structure Tiny where
  id : Nat
  created : Int
deriving DecidableEq, Repr

/-- Insert after the rightmost entry that is no newer (`rposition ... map_or(0, |i| i + 1)`). -/
def insertByTime (tl : List Tiny) (p : Tiny) : List Tiny :=
  let pos := (tl.reverse.dropWhile fun q => decide (p.created < q.created)).length
  tl.take pos ++ p :: tl.drop pos

/-- `push_capped` (post_store.rs:97-130): new timeline (oldest first) and evicted IDs. -/
def push (cap : Nat) (sorted : Bool) (tl : List Tiny) (p : Tiny) : List Tiny × List Nat :=
  let over := tl.length + 1 - cap
  if sorted then
    if cap ≤ tl.length ∧ tl.head?.any (fun q => decide (p.created < q.created)) then (tl, [p.id])
    else (insertByTime (tl.drop over) p, (tl.take over).map Tiny.id)
  else (tl.drop over ++ [p], (tl.take over).map Tiny.id)

def Sorted (tl : List Tiny) : Prop := tl.Pairwise fun a b => a.created ≤ b.created

theorem insertByTime_perm (tl : List Tiny) (p : Tiny) : (insertByTime tl p).Perm (p :: tl) := by
  unfold insertByTime
  exact List.perm_middle.trans (by simp)

theorem insertByTime_sorted {tl : List Tiny} (h : Sorted tl) (p : Tiny) :
    Sorted (insertByTime tl p) := by
  unfold insertByTime
  generalize hd : tl.reverse.dropWhile (fun q => decide (p.created < q.created)) = d
  have e : tl = d.reverse ++ (tl.reverse.takeWhile fun q => decide (p.created < q.created)).reverse := by
    have := List.takeWhile_append_dropWhile (p := fun q => decide (p.created < q.created))
      (l := tl.reverse)
    rw [hd] at this
    simpa using (congrArg List.reverse this).symm
  have ht : ∀ q ∈ tl.reverse.takeWhile (fun q => decide (p.created < q.created)),
      p.created < q.created := fun q hq => by
    simpa using List.all_eq_true.1 (List.all_takeWhile (l := tl.reverse)) q hq
  generalize tl.reverse.takeWhile (fun q => decide (p.created < q.created)) = w at *
  have hdl : ∀ q ∈ d, q.created ≤ p.created := by
    cases d with
    | nil => simp
    | cons x xs =>
      have hx : ¬p.created < x.created := by
        have := List.head?_dropWhile_not (fun q => decide (p.created < q.created)) tl.reverse
        rw [hd] at this; simpa using this
      rw [e] at h
      have h := (List.pairwise_append.1 h).1
      rw [List.pairwise_reverse, List.pairwise_cons] at h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · have := h.1 q hq; omega
  have h1 : tl.take d.length = d.reverse := by rw [e]; exact List.take_left' (by simp)
  have h2 : tl.drop d.length = w.reverse := by rw [e]; exact List.drop_left' (by simp)
  simp only [h1, h2]
  rw [e] at h
  obtain ⟨ha, hb, hc⟩ := List.pairwise_append.1 h
  refine List.pairwise_append.2 ⟨ha, List.pairwise_cons.2 ⟨fun q hq => ?_, hb⟩, ?_⟩
  · have := ht q (by simpa using hq); omega
  · intro a haa b hbb
    rcases List.mem_cons.1 hbb with rfl | hbb
    · exact hdl a (by simpa using haa)
    · exact hc a haa b hbb

/-- Whatever the mode, a push neither loses nor invents an entry: it is kept or reported evicted. -/
theorem push_perm (cap : Nat) (sorted : Bool) (tl : List Tiny) (p : Tiny) :
    ((push cap sorted tl p).1.map Tiny.id ++ (push cap sorted tl p).2).Perm
      (p.id :: tl.map Tiny.id) := by
  have key : ∀ n, (p.id :: ((tl.drop n).map Tiny.id ++ (tl.take n).map Tiny.id)).Perm
      (p.id :: tl.map Tiny.id) := by
    intro n
    refine List.Perm.cons _ (List.perm_append_comm.trans ?_)
    rw [← List.map_append, List.take_append_drop]
  unfold push
  dsimp only
  split
  · split
    · exact List.perm_append_comm
    · exact (((insertByTime_perm _ p).map _).append_right _).trans (key _)
  · refine List.Perm.trans ?_ (key (tl.length + 1 - cap))
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    exact List.perm_middle

/-- After initialization a timeline is exactly the `cap` most recent of what was offered. -/
theorem push_topK {cap : Nat} (hc : 0 < cap) {tl : List Tiny} (h : Sorted tl)
    (hl : tl.length ≤ cap) (p : Tiny) :
    Sorted (push cap true tl p).1 ∧
    TopK Tiny.created cap (p :: tl) (push cap true tl p).1.reverse := by
  unfold push
  simp only [ite_true]
  split
  · rename_i hh
    refine ⟨h, TopK.of_split (rest := [p]) ?_ ?_ (List.pairwise_reverse.2 h) (by simp; omega)⟩
    · exact List.perm_append_comm.trans ((List.reverse_perm tl).cons p)
    · intro a ha b hb
      rw [List.mem_singleton] at hb; subst hb
      cases tl with
      | nil => simp at ha
      | cons q tl =>
        have h1 : b.created < q.created := by simpa using hh.2
        rcases List.mem_cons.1 (List.mem_reverse.1 ha) with rfl | ha
        · omega
        · have := (List.pairwise_cons.1 h).1 a ha; omega
  · rename_i hh
    have hs' := insertByTime_sorted (h.sublist (List.drop_sublist (tl.length + 1 - cap) tl)) p
    have hp := insertByTime_perm (tl.drop (tl.length + 1 - cap)) p
    refine ⟨hs', TopK.of_split (rest := tl.take (tl.length + 1 - cap)) ?_ ?_
      (List.pairwise_reverse.2 hs') ?_⟩
    · refine ((List.reverse_perm _).append_right _).trans ((hp.append_right _).trans ?_)
      refine List.Perm.cons _ (List.perm_append_comm.trans ?_)
      rw [List.take_append_drop]
    · intro a ha b hb
      have ha := hp.mem_iff.1 (List.mem_reverse.1 ha)
      rcases List.mem_cons.1 ha with rfl | ha
      · -- the evicted entry is the head, which is not newer than the new post
        have hlt : cap ≤ tl.length := by
          have := List.length_pos_of_mem hb; simp at this; omega
        have h1 : tl.length + 1 - cap = 1 := by omega
        rw [h1] at hb
        cases tl with
        | nil => simp at hb
        | cons q tl =>
          simp at hb; subst hb
          simp only [List.head?_cons, Option.any_some, decide_eq_true_eq, not_and] at hh
          have := hh hlt; omega
      · have h := h
        unfold Sorted at h
        rw [← List.take_append_drop (tl.length + 1 - cap) tl, List.pairwise_append] at h
        exact h.2.2 b hb a ha
    · rw [List.length_reverse, hp.length_eq]; simp; omega

theorem push_length {cap : Nat} (hc : 0 < cap) (sorted : Bool) {tl : List Tiny}
    (hl : tl.length ≤ cap) (p : Tiny) : (push cap sorted tl p).1.length ≤ cap := by
  unfold push
  dsimp only
  split
  · split
    · exact hl
    · rw [(insertByTime_perm _ p).length_eq]; simp; omega
  · simp; omega

/-- `trim_old_posts` on one timeline: pop the front while over capacity or expired. -/
def trim (cap : Nat) (now ret : Int) : List Tiny → List Tiny
  | [] => []
  | t :: ts => if cap < (t :: ts).length ∨ ret < now - t.created then trim cap now ret ts else t :: ts

theorem trim_suffix (cap : Nat) (now ret : Int) (tl : List Tiny) : trim cap now ret tl <:+ tl := by
  induction tl with
  | nil => simp [trim]
  | cons t ts ih =>
    unfold trim; split
    · exact ih.trans (List.suffix_cons ..)
    · exact List.suffix_refl _

/-- On a sorted timeline trimming leaves only unexpired posts, at most `cap` of them, and only
drops an unexpired post when `cap` posts at least as new are kept. -/
theorem trim_spec {cap : Nat} {now ret : Int} {tl : List Tiny} (h : Sorted tl) :
    (trim cap now ret tl).length ≤ cap ∧ (∀ t ∈ trim cap now ret tl, now - t.created ≤ ret) ∧
    (∀ t ∈ tl, now - t.created ≤ ret → t ∉ trim cap now ret tl →
      (trim cap now ret tl).length = cap ∧ ∀ u ∈ trim cap now ret tl, t.created ≤ u.created) := by
  induction tl with
  | nil => simp [trim]
  | cons t ts ih =>
    have hc := List.pairwise_cons.1 h
    replace ih := ih hc.2
    by_cases hh : cap < (t :: ts).length ∨ ret < now - t.created
    · simp only [trim, hh, ite_true]
      refine ⟨ih.1, ih.2.1, fun x hx hf hn => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · have hsub := (trim_suffix cap now ret ts).sublist
        refine ⟨?_, fun u hu => hc.1 u (hsub.mem hu)⟩
        have hlen : cap ≤ ts.length := by
          rcases hh with hh | hh
          · simp at hh; omega
          · omega
        have hfr : ∀ y ∈ ts, now - y.created ≤ ret := fun y hy => by have := hc.1 y hy; omega
        clear ih hh h hc hn hf hx hsub
        induction ts with
        | nil => simp at hlen; simp [trim, hlen]
        | cons y ys iy =>
          have := hfr y (by simp)
          unfold trim
          split
          · rename_i hz
            exact iy (by simp at hz; omega) (fun z hz => hfr z (by simp [hz]))
          · rename_i hz; simp at hz hlen ⊢; omega
      · exact ih.2.2 x hx hf hn
    · simp only [trim, hh, ite_false]
      refine ⟨by omega, fun x hx => ?_, fun x hx _ hn => absurd hx hn⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hc.1 x hx; omega

/-! ### The store -/

structure Store where
  posts : Nat → Option Post := fun _ => none
  originals : Nat → List Tiny := fun _ => []
  secondary : Nat → List Tiny := fun _ => []
  videos : Nat → List Tiny := fun _ => []
  deleted : Nat → Bool := fun _ => false
  ready : Bool := true

def put {β : Type} (f : Nat → β) (k : Nat) (v : β) : Nat → β := fun x => if x = k then v else f x

def isOriginal (p : Post) : Bool := !p.isReply && !p.isRetweet

/-- A repost inherits its source's video only if the source is already stored. -/
def videoEligible (posts : Nat → Option Post) (p : Post) : Bool :=
  !p.isReply && (p.hasVideo || (p.isRetweet &&
    ((p.source.bind posts).any fun q => !q.isReply && q.hasVideo)))

/-- One iteration of `insert_posts_internal` (post_store.rs:216-292). -/
def insertOne (cap : Nat) (s : Store) (p : Post) : Store :=
  if s.deleted p.id then s else
  let posts := put s.posts p.id (some p)
  if (s.posts p.id).isSome then { s with posts } else
  let t : Tiny := ⟨p.id, p.created⟩
  let main := if isOriginal p then s.originals else s.secondary
  let r := push cap s.ready (main p.author) t
  let v := if videoEligible posts p then push cap s.ready (s.videos p.author) t
    else (s.videos p.author, [])
  { s with
    posts := fun i => if (r.2 ++ v.2).contains i then none else posts i
    originals := if isOriginal p then put s.originals p.author r.1 else s.originals
    secondary := if isOriginal p then s.secondary else put s.secondary p.author r.1
    videos := put s.videos p.author v.1 }

/-- The time gate of `insert_posts` (post_store.rs:176-190). -/
def admissible (now ret : Int) (p : Post) : Bool :=
  decide (p.created ≤ now + 5 ∧ now - p.created ≤ ret)

/-- `mark_as_deleted`: drop the payload, leave a tombstone, log the deletion under user 0. -/
def markDeleted (s : Store) (id : Nat) (deletedAt : Int) : Store :=
  { s with
    posts := put s.posts id none
    deleted := put s.deleted id true
    originals := put s.originals 0 (s.originals 0 ++ [⟨id, deletedAt⟩]) }

/-- Everything a running store does to its maps between trims. -/
inductive Event where
  | insert (p : Post)
  | delete (id : Nat) (deletedAt : Int)

def step (cap : Nat) (s : Store) : Event → Store
  | .insert p => insertOne cap s p
  | .delete i t => markDeleted s i t

/-- A deleted post has no payload, so no scan can return it. -/
def Buried (s : Store) : Prop := ∀ i, s.deleted i → s.posts i = none

theorem step_deleted (cap : Nat) (s : Store) (e : Event) (i : Nat) (h : s.deleted i) :
    (step cap s e).deleted i := by
  cases e with
  | insert p => simp only [step, insertOne]; split <;> (try split) <;> exact h
  | delete j t => simp only [step, markDeleted, put]; split <;> simp_all

theorem step_buried (cap : Nat) {s : Store} (h : Buried s) (e : Event) :
    Buried (step cap s e) := by
  intro i hi
  cases e with
  | insert p =>
    simp only [step, insertOne] at hi ⊢
    split at hi
    · rename_i hd; simp only [hd, ite_true]; exact h i hi
    · rename_i hd
      simp only [hd]
      have hne : ∀ hdi : s.deleted i, i ≠ p.id := fun hdi e => hd (e ▸ hdi)
      split at hi <;> rename_i ho <;> simp only [ho] at hi ⊢ <;>
        simp [put, hne hi, h i hi]
  | delete j t =>
    simp only [step, markDeleted, put] at hi ⊢
    split
    · rfl
    · rename_i hj; simp only [hj, ite_false] at hi; exact h i hi

/-- Deletion wins over any later (re)delivery, in any interleaving, while the tombstone exists. -/
theorem deleted_never_returns (cap : Nat) (events : List Event) (s : Store) (hs : Buried s)
    (i : Nat) (t : Int) :
    (events.foldl (step cap) (step cap s (.delete i t))).posts i = none := by
  have gen : ∀ (es : List Event) (s : Store), Buried s → s.deleted i →
      Buried (es.foldl (step cap) s) ∧ (es.foldl (step cap) s).deleted i := by
    intro es
    induction es with
    | nil => intro s h1 h2; exact ⟨h1, h2⟩
    | cons e es ih =>
      intro s h1 h2
      exact ih _ (step_buried cap h1 e) (step_deleted cap s e i h2)
  have := gen events _ (step_buried cap hs (.delete i t)) (by simp [step, markDeleted, put])
  exact this.1 i this.2

/-- The tombstone may be trimmed once the deletion itself is older than the retention window: by
then the time gate rejects the post, now and later. External contract: a post is deleted no
earlier than it was created. -/
theorem tombstone_expiry_safe {now ret deletedAt : Int} {p : Post} (hp : p.created ≤ deletedAt)
    (hx : ret < now - deletedAt) {later : Int} (hl : now ≤ later) :
    admissible later ret p = false := by
  simp only [admissible, decide_eq_false_iff_not]; omega
/-! ### Reading -/

structure Read where
  now : Int
  ret : Int
  viewer : Nat
  excluded : List Nat := []

def selfRepost (viewer : Nat) (p : Post) : Bool := p.isRetweet && p.sourceUser == some viewer

/-- The reply rule (post_store.rs:399-426): not a reply, or its parent is stored and is an
original, or the parent answers the conversation root and the author replied to is followed. -/
def replyOk (posts : Nat → Option Post) (followed : List Nat) (p : Post) : Bool :=
  match p.replyTo with
  | none => true
  | some r => match posts r with
    | none => false
    | some q => (!q.isRetweet && !q.isReply) || match p.conversation with
      | none => false
      | some c => q.replyTo == some c && p.replyUser.any followed.contains

/-- `get_posts_from_map` for one user (post_store.rs:376-430). The `scan` budget (500) is spent
before payload lookup, the self-repost rule and the reply rule; `per` is applied after them. -/
def scanUser (posts : Nat → Option Post) (r : Read) (scan per : Nat) (followed : List Nat)
    (tl : List Tiny) : List Post :=
  (((((tl.reverse.takeWhile fun t => decide (r.now - r.ret ≤ t.created)).filter fun t =>
    !r.excluded.contains t.id).take scan).filterMap fun t => posts t.id).filter fun p =>
      !selfRepost r.viewer p && (followed.isEmpty || replyOk posts followed p)).take per

/-- `get_all_posts_by_users`. `reach₁` and `reach₂` count the users visited before the request
timeout fires in each stage; no timeout means `reach ≥ users.length`. -/
def allPosts (s : Store) (r : Read) (scan perOrig perSec : Nat) (users : List Nat)
    (reach₁ reach₂ : Nat) : List Post :=
  (users.take reach₁).flatMap (fun u => scanUser s.posts r scan perOrig [] (s.originals u)) ++
  if 0 < perSec ∧ users.length ≤ reach₁ then
    (users.take reach₂).flatMap fun u => scanUser s.posts r scan perSec users (s.secondary u)
  else []

theorem scanUser_mem {posts : Nat → Option Post} {r : Read} {scan per : Nat}
    {followed : List Nat} {tl : List Tiny} {p : Post}
    (h : p ∈ scanUser posts r scan per followed tl) :
    (∃ t ∈ tl, posts t.id = some p ∧ r.now - r.ret ≤ t.created ∧ t.id ∉ r.excluded) ∧
    selfRepost r.viewer p = false ∧ (followed ≠ [] → replyOk posts followed p) := by
  have h := List.mem_of_mem_take h
  simp only [List.mem_filter, List.mem_filterMap, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true] at h
  obtain ⟨⟨t, ht, hp⟩, h1, h2⟩ := h
  have ht := List.mem_filter.1 (List.mem_of_mem_take ht)
  refine ⟨⟨t, ?_, hp, ?_, by simpa using ht.2⟩, h1, fun hn => ?_⟩
  · exact List.mem_reverse.1 ((List.takeWhile_sublist _).mem ht.1)
  · simpa using List.all_eq_true.1 (List.all_takeWhile (l := tl.reverse)) t ht.1
  · rcases h2 with h2 | h2
    · exact absurd (List.isEmpty_iff.1 h2) hn
    · exact h2

/-- On a sorted timeline, stopping at the first expired entry loses nothing. -/
theorem takeWhile_fresh {tl : List Tiny} (h : Sorted tl) (cut : Int) :
    tl.reverse.takeWhile (fun t => decide (cut ≤ t.created)) =
      tl.reverse.filter fun t => decide (cut ≤ t.created) := by
  replace h : tl.reverse.Pairwise fun a b => b.created ≤ a.created := List.pairwise_reverse.2 h
  generalize tl.reverse = l at *
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [List.pairwise_cons] at h
    by_cases ht : cut ≤ t.created
    · simp [ht, ih h.2]
    · have : ts.filter (fun t => decide (cut ≤ t.created)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := h.1 x hx; simp; omega
      simp [ht, this]

/-- The scan budget is spent on posts the reply rule later rejects: if the newest `scan` eligible
entries all fail, the user contributes nothing, however many acceptable posts lie behind them. -/
theorem scan_budget_starves (posts : Nat → Option Post) (r : Read) (scan per : Nat)
    (followed : List Nat) (tl : List Tiny) (hf : followed ≠ [])
    (h : ∀ t ∈ ((tl.reverse.takeWhile fun t => decide (r.now - r.ret ≤ t.created)).filter
      fun t => !r.excluded.contains t.id).take scan, ∀ p, posts t.id = some p →
        replyOk posts followed p = false) : scanUser posts r scan per followed tl = [] := by
  unfold scanUser
  rw [List.filter_eq_nil_iff.2, List.take_nil]
  intro p hp
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hp
  have : followed.isEmpty = false := by cases followed <;> simp_all
  simp [h t ht p e, this]

theorem flatMap_length_le {α β : Type} (f : α → List β) (k : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ l.length * k
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := flatMap_length_le f k l fun b hb => h b (by simp [hb])
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem flatMap_take_prefix {α β : Type} (f : α → List β) (l : List α) (n : Nat) :
    (l.take n).flatMap f <+: l.flatMap f := by
  conv => rhs; rw [← List.take_append_drop n l, List.flatMap_append]
  exact List.prefix_append ..

/-- A timeout can only cut the result short; it never adds or reorders posts. -/
theorem allPosts_timeout_prefix (s : Store) (r : Read) (scan o c : Nat) (users : List Nat)
    (r₁ r₂ : Nat) : allPosts s r scan o c users r₁ r₂ <+:
      allPosts s r scan o c users users.length users.length := by
  unfold allPosts
  by_cases h : users.length ≤ r₁
  · rw [List.take_of_length_le h, List.take_of_length_le (Nat.le_refl _)]
    simp only [h, Nat.le_refl, and_true]
    split
    · exact (List.prefix_append_right_inj _).2 (flatMap_take_prefix ..)
    · exact List.prefix_refl _
  · simp only [h, and_false, ite_false, List.append_nil, List.take_length]
    exact (flatMap_take_prefix ..).trans (List.prefix_append ..)

/-- Per-author limits bound the pool before ranking. -/
theorem allPosts_length (s : Store) (r : Read) (scan o c : Nat) (users : List Nat)
    (r₁ r₂ : Nat) : (allPosts s r scan o c users r₁ r₂).length ≤ users.length * (o + c) := by
  refine Nat.le_trans (allPosts_timeout_prefix ..).length_le ?_
  have hs : ∀ f tl k, (scanUser s.posts r scan k f tl).length ≤ k := by
    intro f tl k; unfold scanUser; simp; omega
  simp only [allPosts, List.length_append, List.take_length, Nat.mul_add]
  have h1 := flatMap_length_le (fun u => scanUser s.posts r scan o [] (s.originals u)) o users
    fun u _ => hs ..
  have h2 := flatMap_length_le (fun u => scanUser s.posts r scan c users (s.secondary u)) c users
    fun u _ => hs ..
  split
  · omega
  · rw [List.length_nil]; omega

/-- External contract on upstream data: a post ID has one author, one creation time and one kind. -/
structure Facts where
  author : Nat → Nat
  created : Nat → Int
  original : Nat → Bool

def Facts.Fits (f : Facts) (p : Post) : Prop :=
  f.author p.id = p.author ∧ f.created p.id = p.created ∧ f.original p.id = isOriginal p

/-- Timelines and payloads agree with the facts. User 0 is the deletion log, not an author. -/
structure Consistent (f : Facts) (s : Store) : Prop where
  posts : ∀ i p, s.posts i = some p → p.id = i ∧ f.Fits p
  originals : ∀ u, u ≠ 0 → ∀ t ∈ s.originals u,
    f.author t.id = u ∧ f.created t.id = t.created ∧ f.original t.id = true
  secondary : ∀ u, u ≠ 0 → ∀ t ∈ s.secondary u,
    f.author t.id = u ∧ f.created t.id = t.created ∧ f.original t.id = false
  videos : ∀ u, u ≠ 0 → ∀ t ∈ s.videos u, f.author t.id = u ∧ f.created t.id = t.created

theorem empty_consistent (f : Facts) (b : Bool) : Consistent f { ready := b } := by
  constructor <;> simp

theorem push_mem {cap : Nat} {sorted : Bool} {tl : List Tiny} {p t : Tiny}
    (h : t ∈ (push cap sorted tl p).1) : t = p ∨ t ∈ tl := by
  unfold push at h
  dsimp only at h
  split at h
  · split at h
    · exact .inr h
    · rcases List.mem_cons.1 ((insertByTime_perm _ p).mem_iff.1 h) with h | h
      · exact .inl h
      · exact .inr (List.mem_of_mem_drop h)
  · rcases List.mem_append.1 h with h | h
    · exact .inr (List.mem_of_mem_drop h)
    · exact .inl (by simpa using h)

theorem of_ite_none {β : Type} {c : Prop} [Decidable c] {x : Option β} {q : β}
    (h : (if c then none else x) = some q) : x = some q := by
  split at h
  · simp at h
  · exact h

theorem insertOne_consistent {f : Facts} {s : Store} (h : Consistent f s) (cap : Nat) {p : Post}
    (hp : f.Fits p) : Consistent f (insertOne cap s p) := by
  have hpost : ∀ i q, put s.posts p.id (some p) i = some q → q.id = i ∧ f.Fits q := by
    intro i q hq
    unfold put at hq
    split at hq
    · cases hq; exact ⟨by simp_all, hp⟩
    · exact h.posts i q hq
  unfold insertOne
  split
  · exact h
  · dsimp only
    split
    · exact ⟨hpost, h.originals, h.secondary, h.videos⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i q hq
        dsimp only at hq
        exact hpost i q (of_ite_none hq)
      · intro u hu t ht
        dsimp only at ht
        split at ht
        · rename_i ho
          unfold put at ht
          split at ht
          · rename_i hu'
            rcases push_mem ht with rfl | ht
            · exact ⟨by simp [hp.1, hu'], hp.2.1, by simp [hp.2.2, ho]⟩
            · exact h.originals u hu t (by simpa [ho, hu'] using ht)
          · exact h.originals u hu t ht
        · exact h.originals u hu t ht
      · intro u hu t ht
        dsimp only at ht
        split at ht
        · exact h.secondary u hu t ht
        · rename_i ho
          unfold put at ht
          split at ht
          · rename_i hu'
            rcases push_mem ht with rfl | ht
            · exact ⟨by simp [hp.1, hu'], hp.2.1, by simp [hp.2.2, ho]⟩
            · exact h.secondary u hu t (by simpa [ho, hu'] using ht)
          · exact h.secondary u hu t ht
      · intro u hu t ht
        dsimp only at ht
        unfold put at ht
        split at ht
        · rename_i hu'
          split at ht
          · rcases push_mem ht with rfl | ht
            · exact ⟨by simp [hp.1, hu'], hp.2.1⟩
            · exact h.videos u hu t (by simpa [hu'] using ht)
          · exact h.videos u hu t (by simpa [hu'] using ht)
        · exact h.videos u hu t ht

theorem markDeleted_consistent {f : Facts} {s : Store} (h : Consistent f s) (i : Nat) (d : Int) :
    Consistent f (markDeleted s i d) := by
  refine ⟨?_, ?_, h.secondary, h.videos⟩
  · intro j q hq
    simp only [markDeleted, put] at hq
    split at hq
    · simp at hq
    · exact h.posts j q hq
  · intro u hu t ht
    simp only [markDeleted, put, hu, ite_false] at ht
    exact h.originals u hu t ht

/-- Consistency survives any sequence of inserts and deletes. -/
theorem run_consistent (f : Facts) (cap : Nat) (events : List Event) (s : Store)
    (h : Consistent f s) (he : ∀ p, .insert p ∈ events → f.Fits p) :
    Consistent f (events.foldl (step cap) s) := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    refine ih _ ?_ fun p hp => he p (by simp [hp])
    cases e with
    | insert p => exact insertOne_consistent h cap (he p (by simp))
    | delete i t => exact markDeleted_consistent h i t

/-- `BLACKLISTED_USER_IDS` and the request normalization in `get_in_network_posts`. -/
def requestUsers (limit : Nat) (blocked following : List Nat) : List Nat :=
  ((dedupBy id [] following).take limit).filter fun u => !blocked.contains u

/-- Everything a caller can rely on for a non-video Thunder reply, for every store reached by
inserts and deletes, every timeout, and every order `sort_unstable` may give equal timestamps. -/
theorem thunder_contract {f : Facts} {s : Store} (hc : Consistent f s) (hb : Buried s) (r : Read)
    (scan o c limit maxResults : Nat) (blocked following : List Nat) (h0 : 0 ∉ following)
    (r₁ r₂ : Nat) {out : List Post}
    (h : TopK Post.created maxResults
      (allPosts s r scan o c (requestUsers limit blocked following) r₁ r₂) out) :
    out.length ≤ maxResults ∧ out.length ≤ limit * (o + c) ∧
    out.Pairwise (fun a b => b.created ≤ a.created) ∧
    ∀ p ∈ out, p.author ∈ following ∧ p.author ∉ blocked ∧ r.now - r.ret ≤ p.created ∧
      p.id ∉ r.excluded ∧ s.deleted p.id = false ∧ selfRepost r.viewer p = false ∧
      (isOriginal p = false → replyOk s.posts (requestUsers limit blocked following) p) := by
  have hl := h.length
  have hlen := allPosts_length s r scan o c (requestUsers limit blocked following) r₁ r₂
  have hu : (requestUsers limit blocked following).length ≤ limit := by
    refine Nat.le_trans (List.length_filter_le ..) ?_
    simp; omega
  refine ⟨by omega, ?_, h.sorted, fun p hp => ?_⟩
  · have := Nat.mul_le_mul_right (o + c) hu; omega
  · have hp := h.mem hp
    have done : ∀ u ∈ requestUsers limit blocked following, ∀ t : Tiny, f.author t.id = u →
        f.created t.id = t.created → s.posts t.id = some p → r.now - r.ret ≤ t.created →
        t.id ∉ r.excluded → p.author ∈ following ∧ p.author ∉ blocked ∧
          r.now - r.ret ≤ p.created ∧ p.id ∉ r.excluded ∧ s.deleted p.id = false := by
      intro u hu t h1 h2 h3 h4 h5
      obtain ⟨e, h6, h7, -⟩ := hc.posts _ _ h3
      rw [e] at h6 h7
      have hu := List.mem_filter.1 hu
      have hm := (dedupBy_sublist id [] following).mem (List.mem_of_mem_take hu.1)
      refine ⟨by rw [← h6, h1]; exact hm, by rw [← h6, h1]; simpa using hu.2, by omega,
        by rw [e]; exact h5, ?_⟩
      cases hd : s.deleted p.id with
      | false => rfl
      | true => rw [e] at hd; rw [hb _ hd] at h3; simp at h3
    have nz : ∀ u ∈ requestUsers limit blocked following, u ≠ 0 := by
      intro u hu e
      have := (dedupBy_sublist id [] following).mem
        (List.mem_of_mem_take (List.mem_filter.1 hu).1)
      exact h0 (e ▸ this)
    unfold allPosts at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨u, hu, hp⟩ := List.mem_flatMap.1 hp
      have hu := List.mem_of_mem_take hu
      obtain ⟨⟨t, ht, h3, h4, h5⟩, h6, -⟩ := scanUser_mem hp
      obtain ⟨h1, h2, ho⟩ := hc.originals u (nz u hu) t ht
      obtain ⟨a, b, c, d, e⟩ := done u hu t h1 h2 h3 h4 h5
      refine ⟨a, b, c, d, e, h6, fun hn => ?_⟩
      obtain ⟨e', -, -, h8⟩ := hc.posts _ _ h3
      rw [e', ho, hn] at h8; simp at h8
    · split at hp
      · obtain ⟨u, hu, hp⟩ := List.mem_flatMap.1 hp
        have hu := List.mem_of_mem_take hu
        obtain ⟨⟨t, ht, h3, h4, h5⟩, h6, h7⟩ := scanUser_mem hp
        obtain ⟨h1, h2, -⟩ := hc.secondary u (nz u hu) t ht
        obtain ⟨a, b, c, d, e⟩ := done u hu t h1 h2 h3 h4 h5
        exact ⟨a, b, c, d, e, h6, fun _ => h7 (List.ne_nil_of_mem hu)⟩
      · simp at hp

theorem scanUser_ids {f : Facts} {s : Store} (hc : Consistent f s) (r : Read) (scan per : Nat)
    (followed : List Nat) (tl : List Tiny) :
    ((scanUser s.posts r scan per followed tl).map Post.id).Sublist (tl.map Tiny.id).reverse := by
  have fm : ∀ l : List Tiny, ((l.filterMap fun t => s.posts t.id).map Post.id).Sublist
      (l.map Tiny.id) := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      cases hp : s.posts t.id with
      | none => simp only [List.filterMap_cons, hp]; exact ih.cons _
      | some p =>
        simp only [List.filterMap_cons, hp, List.map_cons, (hc.posts _ _ hp).1]
        exact ih.cons_cons _
  unfold scanUser
  rw [← List.map_reverse]
  refine (((List.take_sublist ..).trans List.filter_sublist).map _).trans ((fm _).trans ?_)
  exact ((List.take_sublist ..).trans (List.filter_sublist.trans
    (List.takeWhile_sublist _))).map _

/-- If no timeline holds an ID twice, no post is returned twice. -/
theorem allPosts_nodup {f : Facts} {s : Store} (hc : Consistent f s) (r : Read)
    (scan o c : Nat) {users : List Nat} (hu : users.Nodup) (h0 : 0 ∉ users)
    (ho : ∀ u ∈ users, ((s.originals u).map Tiny.id).Nodup)
    (hs : ∀ u ∈ users, ((s.secondary u).map Tiny.id).Nodup) (r₁ r₂ : Nat) :
    ((allPosts s r scan o c users r₁ r₂).map Post.id).Nodup := by
  refine List.Nodup.sublist ((allPosts_timeout_prefix ..).sublist.map _) ?_
  have stage : ∀ (m : Nat → List Tiny) k fl, (∀ u ∈ users, ((m u).map Tiny.id).Nodup) →
      (∀ u, u ≠ 0 → ∀ t ∈ m u, f.author t.id = u) →
      ((users.flatMap fun u => scanUser s.posts r scan k fl (m u)).map Post.id).Nodup := by
    intro m k fl hm ha
    clear ho hs
    induction users with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append]
      rw [List.nodup_cons] at hu
      refine List.nodup_append.2 ⟨?_, ih hu.2 (fun h => h0 (by simp [h]))
        (fun v hv => hm v (by simp [hv])), ?_⟩
      · exact (((List.reverse_perm _).nodup_iff.2 (hm u (by simp)))).sublist (scanUser_ids hc ..)
      · intro i hi j hj e
        subst e
        have h1 := List.mem_reverse.1 ((scanUser_ids hc ..).mem hi)
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hj
        obtain ⟨v, hv, hp⟩ := List.mem_flatMap.1 hp
        have h2 := List.mem_reverse.1 ((scanUser_ids hc r scan k fl (m v)).mem
          (List.mem_map_of_mem (f := Post.id) hp))
        obtain ⟨t', ht', e'⟩ := List.mem_map.1 h2
        have a1 := ha u (fun e => h0 (by simp [e])) t ht
        have a2 := ha v (fun e => h0 (by simp [← e, hv])) t' ht'
        rw [e', e, a1] at a2
        exact hu.1 (a2 ▸ hv)
  unfold allPosts
  simp only [List.take_length, Nat.le_refl, and_true]
  have h1 := stage s.originals o [] ho fun u hu t ht => (hc.originals u hu t ht).1
  have h2 := stage s.secondary c users hs fun u hu t ht => (hc.secondary u hu t ht).1
  split
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨h1, h2, ?_⟩
    intro i hi j hj e
    subst e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hj
    obtain ⟨u, hu', hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨v, hv, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1
      ((scanUser_ids hc r scan o [] (s.originals u)).mem (List.mem_map_of_mem (f := Post.id) hp)))
    obtain ⟨t', ht', e2⟩ := List.mem_map.1 (List.mem_reverse.1
      ((scanUser_ids hc r scan c users (s.secondary v)).mem (List.mem_map_of_mem (f := Post.id) hq)))
    have a1 := (hc.originals u (fun e => h0 (e ▸ hu')) t ht).2.2
    have a2 := (hc.secondary v (fun e => h0 (e ▸ hv)) t' ht').2.2
    rw [e1] at a1; rw [e2, e, a1] at a2; simp at a2
  · simpa using h1

/-! ### Order-dependent behaviour, on concrete stores -/

/-- Post 1 is an original video; posts 2 and 3 are the same author's video reposts. -/
def v1 : Post := { id := 1, author := 7, created := 1, hasVideo := true }
def v2 : Post := { id := 2, author := 7, created := 2, isRetweet := true, hasVideo := true }
def v3 : Post := { id := 3, author := 7, created := 3, isRetweet := true, hasVideo := true }

/-- The video timeline shares the payload map: when it overflows, the evicted post vanishes from
the ordinary timeline too, although that timeline is under its own cap. Cap 2 stands for 5000. -/
theorem video_overflow_hides_original :
    let s := [v1, v2, v3].foldl (insertOne 2) {}
    (s.originals 7).map Tiny.id = [1] ∧ s.posts 1 = none ∧
    (allPosts s ⟨10, 100, 9, []⟩ 500 50 30 [7] 1 1).map Post.id = [3, 2] := by decide +kernel

def clip : Post := { id := 5, author := 8, created := 1, hasVideo := true }
def share : Post := { id := 6, author := 7, created := 2, isRetweet := true, source := some 5 }

/-- A repost reaches the video timeline only if its source was stored first. -/
theorem repost_video_depends_on_arrival :
    (([clip, share].foldl (insertOne 5) {}).videos 7).map Tiny.id = [6] ∧
    (([share, clip].foldl (insertOne 5) {}).videos 7).map Tiny.id = [] := by decide +kernel

/-- The nodup hypothesis of `allPosts_nodup` can fail. Video overflow drops repost 6's payload,
its source is deleted, and the repost is redelivered: it is no longer video eligible, so it
survives, and its timeline now lists it twice. -/
theorem redelivery_can_duplicate :
    let s := [.insert clip, .insert share, .insert { v1 with id := 8, created := 3 },
      .insert { v1 with id := 9, created := 4 }, .delete 5 5,
      .insert { v1 with id := 10, created := 5 }, .insert share].foldl (step 3) {}
    (allPosts s ⟨10, 100, 9, []⟩ 500 50 30 [7] 1 1).map Post.id = [10, 9, 8, 6, 6] := by
  decide +kernel
end Thunder

/-! ## Snowflake IDs (phoenix-rankall/src/store/snowflake.rs, SnowflakeId.firstIdFor) -/
namespace Snowflake
def epochMs : Nat := 1288834974657
/-- Milliseconds since the Twitter epoch encoded in an ID, and the smallest ID of a millisecond. -/
def ms (id : Nat) : Nat := id / 2 ^ 22
def first (t : Nat) : Nat := t * 2 ^ 22

theorem first_le_iff (t id : Nat) : first t ≤ id ↔ t ≤ ms id := by
  unfold first ms; rw [Nat.le_div_iff_mul_le (by decide)]

/-- An upper bound written `id ≤ firstIdFor t` admits only one ID of millisecond `t`. -/
theorem le_first_iff (t id : Nat) : id ≤ first t ↔ ms id < t ∨ id = first t := by
  unfold first ms; omega

theorem ms_mono {a b : Nat} (h : a ≤ b) : ms a ≤ ms b := Nat.div_le_div_right h
theorem ms_first (t : Nat) : ms (first t) = t := by unfold first ms; omega
end Snowflake

/-! ## SimClusters ANN (simclusters/simclustersann/candidate_source) -/
namespace SimClusters

/-- One cluster's contribution to one post: source weight, post score, the post's fav norm². -/
structure Term where
  w : Rat
  s : Rat
  fav : Rat

def dotOf (ts : List Term) : Rat := (ts.map fun t => t.s * t.w).sum
def normOf (ts : List Term) : Rat := (ts.map fun t => t.s * t.s).sum
def weightOf (ts : List Term) : Rat := (ts.map fun t => t.w * t.w).sum

/-- The accumulator maps, one step per (cluster, post) pair, in whatever order the `Map` iterates. -/
def accStep (m : Nat → Option (Rat × Rat × Rat)) (x : Nat × Term) :
    Nat → Option (Rat × Rat × Rat) := fun i =>
  if i = x.1 then
    let old := (m i).getD (0, 0, 0)
    some (old.1 + x.2.s * x.2.w, old.2.1 + x.2.s * x.2.s, x.2.fav)
  else m i

theorem sum_perm {l₁ l₂ : List Rat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

/-- The loop computes, for each post, the plain dot product and squared norm of its terms. -/
theorem acc_spec (xs : List (Nat × Term)) (m : Nat → Option (Rat × Rat × Rat)) (i : Nat) :
    let ts := (xs.filter fun x => x.1 == i).map (·.2)
    let r := (xs.foldl accStep m) i
    (r.getD (0, 0, 0)).1 = ((m i).getD (0, 0, 0)).1 + dotOf ts ∧
    (r.getD (0, 0, 0)).2.1 = ((m i).getD (0, 0, 0)).2.1 + normOf ts ∧
    (r.isSome ↔ (m i).isSome ∨ ts ≠ []) := by
  induction xs generalizing m with
  | nil => simp [dotOf, normOf]; constructor <;> grind
  | cons x xs ih =>
    have := ih (accStep m x)
    simp only [List.foldl_cons] at this ⊢
    by_cases h : x.1 = i
    · subst h
      simp only [accStep, ite_true, Option.getD_some, Option.isSome_some, true_or, iff_true] at this
      simp only [List.filter_cons, BEq.rfl, ite_true, List.map_cons, dotOf, normOf, List.sum_cons,
        ne_eq, reduceCtorEq, not_false_eq_true, or_true, iff_true] at this ⊢
      refine ⟨by rw [this.1]; grind, by rw [this.2.1]; grind, this.2.2⟩
    · have h' : ¬i = x.1 := fun e => h e.symm
      simp only [accStep, h', ite_false] at this
      simpa [List.filter_cons, h] using this

/-- Cluster iteration order cannot change a score (exact arithmetic). -/
theorem score_order_free {xs ys : List (Nat × Term)} (h : xs.Perm ys) (i : Nat) :
    dotOf ((xs.filter fun x => x.1 == i).map (·.2)) = dotOf ((ys.filter fun x => x.1 == i).map (·.2)) ∧
    normOf ((xs.filter fun x => x.1 == i).map (·.2)) =
      normOf ((ys.filter fun x => x.1 == i).map (·.2)) :=
  ⟨sum_perm (((h.filter _).map _).map _), sum_perm (((h.filter _).map _).map _)⟩

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have : 0 ≤ -x := by grind
    have := Rat.mul_nonneg this this
    grind

theorem sum_sq_nonneg (f : Term → Rat) (ts : List Term) : 0 ≤ (ts.map fun t => f t * f t).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => have := sq_nonneg (f t); simp only [List.map_cons, List.sum_cons]; grind

/-- Cauchy-Schwarz: `score² ≤ ‖source‖² · ‖post‖²` over the matched clusters. -/
theorem cauchy (ts : List Term) : dotOf ts * dotOf ts ≤ weightOf ts * normOf ts := by
  have quad : ∀ (x y : Rat), 0 ≤ x * x * normOf ts - 2 * (x * y * dotOf ts) + y * y * weightOf ts := by
    intro x y
    have h := sum_sq_nonneg (fun t => x * t.s - y * t.w) ts
    have e : (ts.map fun t => (x * t.s - y * t.w) * (x * t.s - y * t.w)).sum =
        x * x * normOf ts - 2 * (x * y * dotOf ts) + y * y * weightOf ts := by
      clear h
      induction ts with
      | nil => simp only [normOf, dotOf, weightOf, List.map_nil, List.sum_nil]; grind
      | cons t ts ih =>
        simp only [normOf, dotOf, weightOf, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; grind
    rw [← e]; exact h
  have hw : 0 ≤ weightOf ts := sum_sq_nonneg (·.w) ts
  by_cases h0 : 0 = weightOf ts
  case neg =>
    have h := quad (weightOf ts) (dotOf ts)
    have h2 : 0 ≤ weightOf ts * (weightOf ts * normOf ts - dotOf ts * dotOf ts) := by grind
    rcases Rat.le_total (a := dotOf ts * dotOf ts) (b := weightOf ts * normOf ts) with h3 | h3
    · exact h3
    · have h4 : 0 ≤ dotOf ts * dotOf ts - weightOf ts * normOf ts := by grind
      have h5 := Rat.mul_nonneg hw h4
      have h6 : weightOf ts * (weightOf ts * normOf ts - dotOf ts * dotOf ts) = 0 := by grind
      rcases Rat.mul_eq_zero.1 h6 with h7 | h7 <;> grind
  case pos =>
    have z : ∀ (l : List Term), weightOf l = 0 → dotOf l = 0 := by
      intro l
      induction l with
      | nil => simp [dotOf]
      | cons t l ih =>
        intro h
        have h1 : 0 ≤ weightOf l := sum_sq_nonneg (·.w) l
        have h2 := sq_nonneg t.w
        simp only [weightOf, List.map_cons, List.sum_cons] at h h1
        have h3 : t.w * t.w = 0 := by grind
        have h4 : t.w = 0 := by rcases Rat.mul_eq_zero.1 h3 with h | h <;> exact h
        have h5 := ih (by simp only [weightOf]; grind)
        simp only [dotOf, List.map_cons, List.sum_cons] at h5 ⊢
        rw [h5, h4]; grind
    rw [z ts h0.symm, ← h0]; grind

/-- Source embedding and inverted index. A cluster lists a post at most once (index contract), so
its contribution is a lookup among the first `top` entries. -/
def terms (emb : List (Nat × Rat)) (index : Nat → List (Nat × Rat × Rat)) (scan top post : Nat) :
    List Term :=
  (emb.take scan).filterMap fun c =>
    (((index c.1).take top).find? fun e => e.1 == post).map fun e => ⟨c.2, e.2.1, e.2.2⟩

def l2Sq (emb : List (Nat × Rat)) : Rat := (emb.map fun c => c.2 * c.2).sum

theorem weight_le (emb : List (Nat × Rat)) (index : Nat → List (Nat × Rat × Rat))
    (scan top post : Nat) : weightOf (terms emb index scan top post) ≤ l2Sq emb := by
  unfold terms
  induction emb generalizing scan with
  | nil => simp [weightOf, l2Sq]
  | cons c emb ih =>
    have hc := sq_nonneg c.2
    have hn : 0 ≤ l2Sq emb := by
      have := sum_sq_nonneg (·.w) (emb.map fun c => ⟨c.2, 0, 0⟩)
      simpa [l2Sq, Function.comp_def] using this
    cases scan with
    | zero => simp only [List.take_zero, List.filterMap_nil, weightOf, l2Sq, List.map_nil,
        List.sum_nil, List.map_cons, List.sum_cons] at hn ⊢; grind
    | succ scan =>
      have ih := ih scan
      rw [List.take_succ_cons, List.filterMap_cons]
      split
      · simp only [l2Sq, List.map_cons, List.sum_cons] at ih ⊢; grind
      · rename_i b hb
        obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hb
        simp only [weightOf, l2Sq, List.map_cons, List.sum_cons] at ih ⊢; grind

/-- The published cosine score never exceeds 1: its square `dot² / (‖source‖² · norm)` has a
numerator bounded by its denominator, for every scan depth and list cut-off. -/
theorem cosine_le_one (emb : List (Nat × Rat)) (index : Nat → List (Nat × Rat × Rat))
    (scan top post : Nat) :
    let ts := terms emb index scan top post
    dotOf ts * dotOf ts ≤ l2Sq emb * normOf ts := by
  intro ts
  have h1 := cauchy ts
  have h2 := weight_le emb index scan top post
  have h3 : 0 ≤ normOf ts := sum_sq_nonneg (·.s) ts
  have := Rat.mul_le_mul_of_nonneg_right h2 h3
  exact Rat.le_trans h1 this

/-- `CosineSimilarityFavL2NormBased` divides by the larger norm, so it is never above cosine. -/
theorem favL2_le_cosine (ts : List Term) (fav : Rat) :
    dotOf ts * dotOf ts * normOf ts ≤ dotOf ts * dotOf ts * max (normOf ts) fav :=
  Rat.mul_le_mul_of_nonneg_left (by grind) (sq_nonneg _)

/-- The post norm only counts scanned clusters. A post found in a single scanned cluster therefore
scores `w / ‖source‖` whatever its own score there was. -/
theorem single_cluster_score (t : Term) :
    dotOf [t] * dotOf [t] = t.w * t.w * normOf [t] := by
  simp [dotOf, normOf]; grind

/-- `tweetId != source && earliest <= tweetId && tweetId <= latest`. -/
def eligible (source : Option Nat) (earliest latest post : Nat) : Bool :=
  source != some post && decide (earliest ≤ post ∧ post ≤ latest)

/-- The age window in milliseconds, up to the one-ID boundary case. -/
theorem eligible_window {source : Option Nat} {t₀ t₁ post : Nat}
    (h : eligible source (Snowflake.first t₀) (Snowflake.first t₁) post) :
    source ≠ some post ∧ t₀ ≤ Snowflake.ms post ∧ Snowflake.ms post ≤ t₁ := by
  simp only [eligible, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  refine ⟨h.1, (Snowflake.first_le_iff ..).1 h.2.1, ?_⟩
  rcases (Snowflake.le_first_iff ..).1 h.2.2 with h1 | h1
  · omega
  · rw [h1, Snowflake.ms_first]; omega

/-- Threshold, sort descending, `take(min(maxNumResults, 1000))`. Scores enter as order-preserving
integers: finite doubles are integer multiples of 2^-1074. -/
def AnnReply (rank : Nat → Int) (minRank : Int) (maxResults : Nat) (posts out : List Nat) : Prop :=
  TopK rank (min maxResults 1000) (posts.filter fun p => decide (minRank ≤ rank p)) out

theorem annReply_spec {rank : Nat → Int} {minRank : Int} {n : Nat} {posts out : List Nat}
    (h : AnnReply rank minRank n posts out) (hn : posts.Nodup) :
    out.length ≤ 1000 ∧ out.length ≤ n ∧ out.Nodup ∧ (∀ p ∈ out, p ∈ posts ∧ minRank ≤ rank p) ∧
    ∀ p ∈ posts, minRank ≤ rank p → p ∉ out →
      out.length = min n 1000 ∧ ∀ q ∈ out, rank p ≤ rank q := by
  have hl := h.length
  refine ⟨by omega, by omega, h.nodup (hn.sublist List.filter_sublist), fun p hp => ?_, ?_⟩
  · simpa using List.mem_filter.1 (h.mem hp)
  · intro p hp hr hno
    obtain ⟨rest, hperm, hb⟩ := h.split
    have hm : p ∈ rest := by
      have := hperm.mem_iff.2 (List.mem_filter.2 ⟨hp, by simpa using hr⟩)
      exact (List.mem_append.1 this).resolve_left hno
    have := hperm.length_eq
    have := List.length_pos_of_mem hm
    simp only [List.length_append] at *
    exact ⟨by omega, fun q hq => hb q hq p hm⟩

/-! ### The home-mixer source (home-mixer/sources/simclusters_source.rs) -/

/-- `sort_dedup_truncate` and `post_signal_ids`: newest first, one entry per post. -/
structure Signal where
  post : Nat
  at' : Int
deriving DecidableEq, Repr

def recentSignals (signals : List Signal) : List Signal :=
  dedupBy Signal.post [] (topK Signal.at' signals.length signals)

theorem recentSignals_spec (signals : List Signal) :
    ((recentSignals signals).map Signal.post).Nodup ∧
    (recentSignals signals).Pairwise (fun a b => b.at' ≤ a.at') ∧
    (∀ p, p ∈ (recentSignals signals).map Signal.post ↔ p ∈ signals.map Signal.post) ∧
    ∀ a ∈ recentSignals signals, ∀ b ∈ signals, a.post = b.post → b.at' ≤ a.at' := by
  have hs := (topK_spec Signal.at' signals.length signals).sorted
  have hm : ∀ x, x ∈ topK Signal.at' signals.length signals ↔ x ∈ signals := by
    intro x; rw [topK, List.take_of_length_le (by simp), List.mem_mergeSort]
  refine ⟨dedupBy_nodup .., hs.sublist (dedupBy_sublist ..), fun p => ?_, ?_⟩
  · rw [recentSignals, dedupBy_keys]; simp [hm]
  · intro a ha b hb e
    exact dedupBy_newest Signal.post hs [] ha ((hm b).2 hb) e

/-- What the shared cache says about one seed. -/
inductive Shared (α : Type) where
  | hit (xs : List α)
  | miss
  | error

/-- `candidates_by_seed` for one seed: pod cache, shared cache, then the ANN service. -/
def bySeed {α : Type} (above : α → Bool) (pod : Option (List α)) (shared : Shared α)
    (ann : Except String (List α)) : Except String (Option (List α)) :=
  match pod, shared with
  | some xs, _ => .ok (some xs)
  | none, .hit xs => .ok (some xs)
  | none, .error => .ok none
  | none, .miss => ann.map fun xs => some (xs.filter above)

def gather {α : Type} (above : α → Bool) (pod : Nat → Option (List α)) (shared : Nat → Shared α)
    (ann : Nat → Except String (List α)) : List Nat → Except String (List (List α))
  | [] => .ok []
  | s :: ss => match bySeed above (pod s) (shared s) (ann s), gather above pod shared ann ss with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok none, .ok r => .ok r
    | .ok (some xs), .ok r => .ok (xs :: r)

/-- One failed ANN call discards the whole source, including seeds served from cache. -/
theorem ann_error_fails_source {α : Type} {above : α → Bool} {pod : Nat → Option (List α)}
    {shared : Nat → Shared α} {ann : Nat → Except String (List α)} {seeds : List Nat} {s : Nat}
    {e : String} (hs : s ∈ seeds) (h1 : pod s = none) (h2 : shared s = .miss)
    (h3 : ann s = .error e) : ∃ e', gather above pod shared ann seeds = .error e' := by
  induction seeds with
  | nil => simp at hs
  | cons a as ih =>
    unfold gather
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨e, by simp [bySeed, h1, h2, h3, Except.map]⟩
    · obtain ⟨e', h⟩ := ih hs
      rw [h]; split <;> simp_all

/-- A shared-cache error drops the seed without an ANN call and without failing the source. -/
theorem shared_error_is_silent {α : Type} (above : α → Bool) (ann : Except String (List α)) :
    bySeed above none .error ann = .ok none := rfl

structure Cand where
  id : Nat
  score : Int
deriving DecidableEq, Repr

/-- Score filter, per-seed quota `max(1, 10000 / seeds)`, merge, truncate, author hydration, and
`retain(author_id != 0)`. `author` is what core-data hydration filled in; 0 when it is missing. -/
def assemble (threshold : Int) (nSeeds maxResults : Nat) (author : Nat → Nat)
    (lists : List (List Cand)) : List Cand :=
  ((queueMerge Cand.id (lists.map fun xs => (xs.filter fun c => decide (threshold < c.score)).take
    (max 1 (10000 / nSeeds))) []).take maxResults).filter fun c => author c.id != 0

theorem assemble_spec (threshold : Int) (n maxResults : Nat) (author : Nat → Nat)
    (lists : List (List Cand)) :
    let out := assemble threshold n maxResults author lists
    out.length ≤ maxResults ∧ (out.map Cand.id).Nodup ∧
    ∀ c ∈ out, threshold < c.score ∧ author c.id ≠ 0 ∧ ∃ xs ∈ lists, c ∈ xs := by
  intro out
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · refine Nat.le_trans (List.length_filter_le ..) ?_; simp; omega
  · exact (queueMerge_nodup Cand.id _ _).sublist
      ((List.filter_sublist.trans (List.take_sublist ..)).map _)
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    obtain ⟨q, hq, hcq⟩ := queueMerge_mem _ (List.mem_of_mem_take h1)
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.1 hq
    have := List.mem_filter.1 (List.mem_of_mem_take hcq)
    exact ⟨by simpa using this.2, by simpa using h2, xs, hx, this.1⟩

/-- With at most 10,000 seeds the per-seed quotas together fit the 10,000 candidate budget. -/
theorem quota_budget {n : Nat} (h0 : 0 < n) (h : n ≤ 10000) : n * max 1 (10000 / n) ≤ 10000 := by
  have : 1 ≤ 10000 / n := (Nat.le_div_iff_mul_le h0).2 (by omega)
  rw [Nat.max_eq_right this]; exact Nat.mul_div_le ..

/-- If core-data hydration fails outright every candidate still has author 0: the source is `Ok`
and empty, not an error. -/
theorem hydration_failure_empties (threshold : Int) (n m : Nat) (lists : List (List Cand)) :
    assemble threshold n m (fun _ => 0) lists = [] := by simp [assemble]
end SimClusters

/-! ## Phoenix two-tower search and its reply
phoenix/xrex/models/recsys_two_tower_model.py, phoenix/xrex/inference/model_runner.py,
phoenix/crates/serving/xai-recsys-engine/src/python.rs -/
namespace TwoTower

/-- One post-table row for one user. `score` is any order embedding of the bfloat16 score. -/
structure Row where
  post : Nat
  eligible : Bool := true
  score : Int
deriving DecidableEq, Repr

/-- `jnp.where(mask, score, finfo.min)`. -/
def masked (floor : Int) (r : Row) : Int := if r.eligible then r.score else floor

theorem countP_split (p : Row → Bool) (l : List Row) :
    l.countP p + l.countP (fun r => !p r) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.countP_cons, List.length_cons]; cases p a <;> simp <;> omega

/-- Dropping floor-scored rows after a masked top-k gives the top-k of the eligible rows alone. -/
theorem masked_topK_filter {floor : Int} {k : Nat} {rows out : List Row}
    (hf : ∀ r ∈ rows, r.eligible → floor < r.score) (h : TopK (masked floor) k rows out) :
    TopK Row.score k (rows.filter (·.eligible)) (out.filter (·.eligible)) := by
  obtain ⟨rest, hp, hb⟩ := h.split
  have hel : ∀ r ∈ rows, r.eligible → masked floor r = r.score := by
    intro r _ h; simp [masked, h]
  have mo : ∀ r ∈ out, r ∈ rows := fun r hr => h.mem hr
  have mr : ∀ r ∈ rest, r ∈ rows := fun r hr => hp.mem_iff.1 (by simp [hr])
  refine TopK.of_split (rest := rest.filter (·.eligible)) ?_ ?_ ?_ ?_
  · rw [← List.filter_append]; exact hp.filter _
  · intro a ha b hb'
    have ha := List.mem_filter.1 ha
    have hb' := List.mem_filter.1 hb'
    have := hb a ha.1 b hb'.1
    rwa [hel a (mo a ha.1) ha.2, hel b (mr b hb'.1) hb'.2] at this
  · have : (out.filter (·.eligible)).Pairwise fun a b => masked floor b ≤ masked floor a :=
      h.sorted.sublist List.filter_sublist
    refine this.imp_of_mem ?_
    intro a b ha hb' hab
    have ha := List.mem_filter.1 ha
    have hb' := List.mem_filter.1 hb'
    rwa [hel a (mo a ha.1) ha.2, hel b (mo b hb'.1) hb'.2] at hab
  · -- either some ineligible row was selected, so no eligible row was left behind, or none was
    have hl := h.length
    have hlen := hp.length_eq
    have hc := (hp.filter (·.eligible)).length_eq
    simp only [List.filter_append, List.length_append] at hc hlen
    by_cases hall : ∀ r ∈ out, r.eligible
    · rw [List.filter_eq_self.2 hall] at hc ⊢
      by_cases hk : k ≤ rows.length
      · omega
      · have : rest = [] := by apply List.eq_nil_of_length_eq_zero; omega
        subst this; simp at hc; omega
    · have ⟨x, hx, hxe⟩ : ∃ x ∈ out, ¬x.eligible := by simpa using hall
      have : rest.filter (·.eligible) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb' he
        have h1 := hb x hx b hb'
        rw [hel b (mr b hb') he] at h1
        have := hf b (mr b hb') he
        simp [masked, hxe] at h1; omega
      rw [this] at hc
      have := List.length_filter_le (fun r : Row => r.eligible) out
      simp at hc; omega

/-- The masked top-k returns `min k n` rows, of which exactly `min k (#eligible)` are eligible.
Masking alone therefore never shortens the reply: the balance is filled with excluded rows. -/
theorem masked_topK_counts {floor : Int} {k : Nat} {rows out : List Row}
    (hf : ∀ r ∈ rows, r.eligible → floor < r.score) (h : TopK (masked floor) k rows out) :
    out.length = min k rows.length ∧
    out.countP (·.eligible) = min k (rows.countP (·.eligible)) := by
  refine ⟨h.length, ?_⟩
  have := (masked_topK_filter hf h).length
  simpa [List.countP_eq_length_filter] using this

/-- An excluded row reaches the reply exactly when fewer than `min k n` rows are eligible. -/
theorem masked_leak_iff {floor : Int} {k : Nat} {rows out : List Row}
    (hf : ∀ r ∈ rows, r.eligible → floor < r.score) (h : TopK (masked floor) k rows out) :
    (∃ r ∈ out, r.eligible = false) ↔ rows.countP (·.eligible) < min k rows.length := by
  obtain ⟨h1, h2⟩ := masked_topK_counts hf h
  have h3 := countP_split (·.eligible) out
  have h4 := List.countP_le_length (p := fun r : Row => r.eligible) (l := rows)
  have : (∃ r ∈ out, r.eligible = false) ↔ 0 < out.countP fun r => !r.eligible := by
    rw [List.countP_pos_iff]; simp
  rw [this]; omega

/-- `slice_and_top_k`: ranking a contiguous slice cannot return a row outside it. -/
theorem slice_topK {k start stop : Nat} {rows out : List Row}
    (h : TopK Row.score k ((rows.take stop).drop start) out) :
    out.length = min k (min stop rows.length - start) ∧ ∀ r ∈ out, r ∈ (rows.take stop).drop start :=
  ⟨by simpa using h.length, fun _ hr => h.mem hr⟩

/-! ### Sharded table layout: global row `g` is row `g / S` of shard `g % S`. -/

/-- `start = (lo - shard + S - 1) // S`, and the same for `end` with `hi`. -/
def shardBound (x shard S : Nat) : Nat := (x + S - 1 - shard) / S

/-- The per-shard window holds exactly the rows whose global index is in `[lo, hi)`. -/
theorem shard_window {S shard : Nat} (hs : shard < S) (lo hi row : Nat) :
    (shardBound lo shard S ≤ row ∧ row < shardBound hi shard S) ↔
      (lo ≤ row * S + shard ∧ row * S + shard < hi) := by
  have key : ∀ x, shardBound x shard S ≤ row ↔ x ≤ row * S + shard := by
    intro x
    unfold shardBound
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
  have h1 := key lo
  have h2 := key hi
  omega

/-- `width = ceil(capacity / S)` is wide enough for every shard's part of the range. -/
theorem shard_width {S shard lo hi cap : Nat} (hs : shard < S) (hc : hi - lo ≤ cap) :
    shardBound hi shard S - shardBound lo shard S ≤ (cap + S - 1) / S := by
  unfold shardBound
  have h0 : 0 < S := by omega
  have h1 : (hi + S - 1 - shard) ≤ (lo + S - 1 - shard) + cap := by omega
  have h2 := Nat.div_le_div_right (c := S) h1
  have h3 : ((lo + S - 1 - shard) + cap) / S ≤ (lo + S - 1 - shard) / S + (cap + S - 1) / S := by
    rw [Nat.div_le_iff_le_mul_add_pred h0]
    have a := Nat.div_add_mod (lo + S - 1 - shard) S
    have b := Nat.mod_lt (lo + S - 1 - shard) h0
    have c := Nat.div_add_mod (cap + S - 1) S
    have d := Nat.mod_lt (cap + S - 1) h0
    rw [Nat.mul_add]; omega
  exact Nat.sub_le_of_le_add (Nat.le_trans (Nat.le_trans h2 h3) (Nat.le_of_eq (Nat.add_comm ..)))

/-! ### Dataset ranges (`_dataset_ranges_from_types`) -/

/-- Maximal runs `(type, start, stop)` of equal dataset types. -/
def runs : Nat → List Nat → List (Nat × Nat × Nat)
  | _, [] => []
  | i, t :: ts => match runs (i + 1) ts with
    | [] => [(t, i, i + 1)]
    | (v, s, e) :: rest => if v = t then (t, i, e) :: rest else (t, i, i + 1) :: (v, s, e) :: rest

/-- `None` for an empty table or when a type occurs in two runs. -/
def datasetRanges (types : List Nat) : Option (List (Nat × Nat × Nat)) :=
  let r := runs 0 types
  if r = [] ∨ ¬(r.map (·.1)).Nodup then none else some r

theorem runs_start (i : Nat) (ts : List Nat) :
    ∀ x ∈ (runs i ts).head?, x.2.1 = i := by
  cases ts with
  | nil => simp [runs]
  | cons t ts => unfold runs; split <;> (try split) <;> simp

theorem runs_spec (types : List Nat) : ∀ (i j v : Nat),
    (∃ r ∈ runs i types, r.1 = v ∧ r.2.1 ≤ j ∧ j < r.2.2) ↔ i ≤ j ∧ types[j - i]? = some v := by
  induction types with
  | nil => intro i j v; simp [runs]
  | cons t ts ih =>
    intro i j v
    have ih := ih (i + 1)
    have hs := runs_start (i + 1) ts
    have step : (i ≤ j ∧ (t :: ts)[j - i]? = some v) ↔
        (j = i ∧ t = v) ∨ (i + 1 ≤ j ∧ ts[j - (i + 1)]? = some v) := by
      rcases Nat.lt_trichotomy j i with h | h | h
      · constructor <;> intro h' <;> omega
      · subst h; simp; omega
      · have : j - i = (j - (i + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ]
        constructor
        · intro h'; exact .inr ⟨h, h'.2⟩
        · rintro (h' | h')
          · omega
          · exact ⟨by omega, h'.2⟩
    rw [step, ← ih j v, runs.eq_2]
    split
    · rename_i h0; rw [h0]; simp; omega
    · rename_i v' s e rest h0
      rw [h0] at hs ⊢
      have hs : s = i + 1 := by simpa using hs
      -- the first run is nonempty
      have hne : s < e := by
        have := (ih s v').1
        clear this
        have hrun : ∀ (ts : List Nat) (i : Nat), ∀ r ∈ runs i ts, r.2.1 < r.2.2 := by
          intro ts
          induction ts with
          | nil => simp [runs]
          | cons a as iha =>
            intro i r hr
            rw [runs.eq_2] at hr
            have := iha (i + 1)
            have hst := runs_start (i + 1) as
            split at hr
            · simp at hr; subst hr; simp
            · rename_i h1
              rw [h1] at this hst
              have hst := by simpa using hst
              split at hr
              · rcases List.mem_cons.1 hr with rfl | hr
                · have := this _ List.mem_cons_self; simp at this ⊢; omega
                · exact this r (List.mem_cons_of_mem _ hr)
              · rcases List.mem_cons.1 hr with rfl | hr
                · simp
                · exact this r hr
        have := hrun ts (i + 1) (v', s, e) (by rw [h0]; simp)
        exact this
      split
      · rename_i hv
        subst hv
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h)
          · by_cases hj : j = i
            · exact .inl ⟨hj, h1⟩
            · exact .inr (.inl ⟨h1, by omega, h3⟩)
          · exact .inr (.inr h)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h)
          · exact .inl ⟨h2, by omega, by omega⟩
          · exact .inl ⟨h1, by omega, h3⟩
          · exact .inr h
      · simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h)
          · exact .inl ⟨by omega, h1⟩
          · exact .inr h
        · rintro (⟨h1, h2⟩ | h)
          · exact .inl ⟨h2, by omega, by omega⟩
          · exact .inr h

/-- When ranges are reported, a dataset's slice holds all of its rows and nothing else, so the
fast slice path searches the same rows as the type mask. -/
theorem datasetRanges_exact {types : List Nat} {rs : List (Nat × Nat × Nat)}
    (h : datasetRanges types = some rs) {v s e : Nat} (hr : (v, s, e) ∈ rs) (j : Nat) :
    (s ≤ j ∧ j < e) ↔ types[j]? = some v := by
  unfold datasetRanges at h
  simp only at h
  split at h
  · simp at h
  · rename_i hn
    simp only [Option.some.injEq] at h
    subst h
    have hn : ((runs 0 types).map (·.1)).Nodup := by
      by_cases hx : ((runs 0 types).map (·.1)).Nodup
      · exact hx
      · exact absurd (.inr hx) hn
    have hs := runs_spec types 0 j v
    simp only [Nat.zero_le, Nat.sub_zero, true_and] at hs
    constructor
    · intro hj; exact hs.1 ⟨_, hr, rfl, hj⟩
    · intro hj
      obtain ⟨⟨v', s', e'⟩, h1, h2, h3⟩ := hs.2 hj
      simp only at h2 h3
      subst h2
      have := List.pairwise_iff_getElem.1 (List.pairwise_map.1 hn)
      obtain ⟨a, ha, ea⟩ := List.getElem_of_mem hr
      obtain ⟨b, hb, eb⟩ := List.getElem_of_mem h1
      rcases Nat.lt_trichotomy a b with hl | hl | hl
      · exact absurd (by rw [ea, eb]) (this a b ha hb hl)
      · subst hl; rw [ea] at eb; simp only [Prod.mk.injEq, true_and] at eb; omega
      · exact absurd (by rw [ea, eb]) (this b a hb ha hl)

/-! ### Cold-start age trim (`_trim_ranges_by_post_age`) -/

/-- New start of a sorted window: `searchsorted(cutoff)`, but never leaving fewer than `largeK`. -/
def trimStart (ids : List Nat) (cutoff largeK : Nat) : Nat :=
  min (ids.countP fun i => decide (i < cutoff)) (ids.length - largeK)

/-- The trim never removes a post younger than the cutoff and always leaves `min largeK n` rows.
When fewer than `largeK` are young enough it keeps over-age posts, so the age limit is soft. -/
theorem trimStart_spec {ids : List Nat} (h : ids.Pairwise (· ≤ ·)) (cutoff largeK : Nat) :
    (∀ i ∈ ids.take (trimStart ids cutoff largeK), i < cutoff) ∧
    min largeK ids.length ≤ (ids.drop (trimStart ids cutoff largeK)).length ∧
    (ids.countP (fun i => decide (cutoff ≤ i)) < min largeK ids.length →
      ∃ i ∈ ids.drop (trimStart ids cutoff largeK), i < cutoff) := by
  have hpre : ∀ (l : List Nat), l.Pairwise (· ≤ ·) →
      ∀ i ∈ l.take (l.countP fun i => decide (i < cutoff)), i < cutoff := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl i hi
      rw [List.pairwise_cons] at hl
      by_cases ha : a < cutoff
      · rw [List.countP_cons_of_pos (by simpa using ha), List.take_succ_cons] at hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ha
        · exact ih hl.2 i hi
      · have : l.countP (fun i => decide (i < cutoff)) = 0 := by
          rw [List.countP_eq_zero]; intro b hb; have := hl.1 b hb; simp; omega
        rw [List.countP_cons_of_neg (by simpa using ha), this] at hi
        simp at hi
  refine ⟨fun i hi => hpre ids h i ?_, ?_, fun hc => ?_⟩
  · exact (List.take_subset_take_left ids (Nat.min_le_left ..)) hi
  · simp only [List.length_drop, trimStart]; omega
  · -- otherwise every kept row is young, and there are at least `min largeK n` of those
    have hlen : min largeK ids.length ≤ (ids.drop (trimStart ids cutoff largeK)).length := by
      simp only [List.length_drop, trimStart]; omega
    have hle : (ids.drop (trimStart ids cutoff largeK)).countP (fun i => decide (cutoff ≤ i)) ≤
        ids.countP fun i => decide (cutoff ≤ i) := (List.drop_sublist ..).countP_le
    rcases Classical.em (∃ i ∈ ids.drop (trimStart ids cutoff largeK), i < cutoff) with hx | hx
    · exact hx
    · have : (ids.drop (trimStart ids cutoff largeK)).countP (fun i => decide (cutoff ≤ i)) =
          (ids.drop (trimStart ids cutoff largeK)).length := by
        rw [List.countP_eq_length]
        intro i hi
        have : ¬i < cutoff := fun hl => hx ⟨i, hi, hl⟩
        simp; omega
      omega

/-! ### Assembling the reply (`reply`, python.rs:779-880) -/

/-- Per dataset: at most `largeK` rows in score order, zero IDs skipped; then the concatenation
is cut to the user's `top_k`. There is no merge by score across datasets. -/
def reply (largeK topK : Nat) (datasets : List (Nat × List Row)) : List (Nat × Row) :=
  (datasets.flatMap fun d => ((d.2.take largeK).filter fun r => r.post != 0).map (d.1, ·)).take topK

theorem reply_length (largeK k : Nat) (ds : List (Nat × List Row)) :
    (reply largeK k ds).length ≤ k := by unfold reply; simp; omega

theorem reply_no_zero (largeK k : Nat) (ds : List (Nat × List Row)) :
    ∀ x ∈ reply largeK k ds, x.2.post ≠ 0 := by
  intro x hx
  obtain ⟨d, -, h⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hx)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  simpa using (List.mem_filter.1 hr).2

/-- Once the earlier datasets fill `top_k`, nothing about the later ones can affect the reply.
With targets `(HOME, HOME_COLD)` a full HOME result removes the dedicated cold-start list. -/
theorem reply_starves (largeK k : Nat) (front back back' : List (Nat × List Row))
    (h : k ≤ (reply largeK k front).length) :
    reply largeK k (front ++ back) = reply largeK k (front ++ back') := by
  have h1 : ∀ tail, reply largeK k (front ++ tail) = reply largeK k front := by
    intro tail
    unfold reply at h ⊢
    rw [List.length_take] at h
    rw [List.flatMap_append, List.take_append_of_le_length (by omega)]
  rw [h1, h1]

/-- When everything fits, every nonzero row of every dataset is returned. -/
theorem reply_complete {largeK k : Nat} {ds : List (Nat × List Row)}
    (h : (reply largeK k ds).length < k) {d : Nat × List Row} (hd : d ∈ ds) {r : Row}
    (hr : r ∈ d.2.take largeK) (h0 : r.post ≠ 0) : (d.1, r) ∈ reply largeK k ds := by
  unfold reply at h ⊢
  rw [List.length_take] at h
  rw [List.take_of_length_le (by omega)]
  exact List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simpa using h0⟩, rfl⟩⟩

/-- The HOME mask includes cold rows (`mask_values`), so when HOME does not fill `top_k` the same
cold post is returned under both labels. `reply` does not deduplicate. -/
theorem reply_repeats_cold :
    let cold : Row := { post := 11, score := 5 }
    let hot : Row := { post := 12, score := 9 }
    (reply 10000 5 [(1, [hot, cold]), (13, [cold])]).map (fun x => (x.1, x.2.post)) =
      [(1, 12), (1, 11), (13, 11)] := by decide +kernel

/-- Neither masking nor `reply` removes an excluded row: with one eligible row and `k = 3`, the
excluded post 7 is served whatever the sort does with ties. -/
theorem masked_row_served {out : List Row}
    (h : TopK (masked (-1000)) 3 [⟨7, false, 90⟩, ⟨8, true, 3⟩] out) :
    7 ∈ (reply 10000 3 [(1, out)]).map (·.2.post) := by
  have hl : out.length = 2 := h.length
  obtain ⟨rest, hp, -⟩ := h.split
  have hr : rest = [] := by
    have := hp.length_eq
    apply List.eq_nil_of_length_eq_zero; simp at this; omega
  subst hr
  have hm : (⟨7, false, 90⟩ : Row) ∈ out := by
    have := hp.mem_iff (a := ⟨7, false, 90⟩); simpa using this
  refine List.mem_map.2 ⟨(1, ⟨7, false, 90⟩), reply_complete ?_ (List.mem_singleton.2 rfl) ?_
    (by decide), rfl⟩
  · unfold reply
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_take,
      List.length_map]
    have := List.length_filter_le (fun r : Row => r.post != 0) (out.take 10000)
    simp only [List.length_take] at this; omega
  · rw [List.take_of_length_le (by rw [hl]; decide)]; exact hm

/-! ### Rank labels (`positions_within_served_type`, phoenix_request.rs:91-104) -/

/-- Counter walk over candidates already sorted by descending score. -/
def countLabels {α : Type} (type : α → Nat) : List α → (Nat → Nat) → List (α × Nat)
  | [], _ => []
  | a :: as, seen =>
    (a, seen (type a) + 1) :: countLabels type as fun t =>
      if t = type a then seen t + 1 else seen t

/-- Each label is one more than the number of better-placed candidates of the same type. -/
theorem countLabels_spec {α : Type} (type : α → Nat) (pre post : List α) (a : α)
    (seen : Nat → Nat) : (countLabels type (pre ++ a :: post) seen)[pre.length]? =
      some (a, seen (type a) + (pre.countP fun b => type b == type a) + 1) := by
  induction pre generalizing seen with
  | nil => simp [countLabels]
  | cons b pre ih =>
    simp only [List.cons_append, countLabels, List.length_cons, List.getElem?_cons_succ, ih,
      List.countP_cons, Option.some.injEq, Prod.mk.injEq, true_and]
    by_cases h : type a = type b
    · simp [h]; omega
    · have h' : ¬type b = type a := fun e => h e.symm
      simp [h, h']

/-- Drop entries without a candidate; order is preserved (`filter_map`). -/
theorem response_order {α : Type} (xs : List (Option α)) (ys : List α) (h : xs.filterMap id = ys) :
    (ys.map some).Sublist xs := by
  subst h
  induction xs with
  | nil => simp
  | cons x xs ih => cases x with
    | none => exact ih.cons _
    | some a => exact ih.cons_cons _
end TwoTower

/-! ## Sources and hydrators (candidate-pipeline, home-mixer/sources, candidate_hydrators) -/
namespace Pipeline

/-- The request facts read by the retrieval sources' `enable` methods. -/
structure Flags where
  cached : Bool := false
  inNetworkOnly : Bool := false
  topics : Nat := 0
  signals : Bool := false
  phoenix : Bool := true
  moe : Bool := false
  simclusters : Bool := true
  sid : Bool := false
  mixer : Bool := false
  popular : Bool := true
  popularVideo : Bool := false
  carousel : Bool := false
  carouselMoe : Bool := false
  moeKilled : Bool := false
deriving DecidableEq

inductive SourceId where
  | thunder | popularPosts | tweetMixer | simclusters | phoenix | phoenixTopics | phoenixMoe
  | popularVideo | sid | cachedPosts
deriving DecidableEq, Repr

/-- `is_topic_request` and `is_bulk_topic_request` (query.rs:331-341). -/
def Flags.narrowTopic (f : Flags) : Bool := decide (0 < f.topics ∧ f.topics ≤ 6)

/-- Declared order of `phoenix_candidate_pipeline.rs`. -/
def sourceOrder : List SourceId := [.thunder, .popularPosts, .tweetMixer, .simclusters, .phoenix,
  .phoenixTopics, .phoenixMoe, .popularVideo, .sid, .cachedPosts]

def enabled (f : Flags) : SourceId → Bool
  | .thunder => !f.cached
  | .popularPosts => !f.cached && !f.inNetworkOnly && f.popular
  | .tweetMixer => f.mixer && !f.inNetworkOnly && !f.cached
  | .simclusters => f.simclusters && !f.inNetworkOnly && !f.cached && f.signals
  | .phoenix => f.phoenix && !f.narrowTopic && !f.inNetworkOnly && !f.cached
  | .phoenixTopics => f.narrowTopic && !f.inNetworkOnly && !f.cached
  | .phoenixMoe => (f.moe || f.carouselMoe && f.carousel) && !f.sid && !f.narrowTopic &&
      !f.inNetworkOnly && !f.cached && !f.moeKilled
  | .popularVideo => f.popularVideo && f.carousel && !f.inNetworkOnly && !f.cached
  | .sid => f.sid && f.topics == 0 && !f.inNetworkOnly && !f.cached && f.signals
  | .cachedPosts => f.cached

theorem cached_request_only_reads_cache {f : Flags} (h : f.cached) :
    sourceOrder.filter (enabled f) = [.cachedPosts] := by
  simp [sourceOrder, enabled, h]

theorem in_network_request_only_reads_thunder {f : Flags} (h : f.inNetworkOnly)
    (hc : f.cached = false) : sourceOrder.filter (enabled f) = [.thunder] := by
  simp [sourceOrder, enabled, h, hc]

/-- Ordinary Phoenix retrieval and topic retrieval are never both on. -/
theorem phoenix_topics_exclusive (f : Flags) :
    ¬(enabled f .phoenix ∧ enabled f .phoenixTopics) := by
  simp only [enabled]; cases f.narrowTopic <;> simp

/-- Turning the SID parameter on switches MOE off for every request, including requests on which
the SID source itself cannot run: bulk topic requests and viewers with no recent signals. -/
theorem sid_flag_disables_moe {f : Flags} (h : f.sid) :
    enabled f .phoenixMoe = false ∧ (0 < f.topics ∨ f.signals = false → enabled f .sid = false) := by
  refine ⟨by simp [enabled, h], ?_⟩
  rintro (h1 | h1)
  · have : (f.topics == 0) = false := by simp; omega
    simp [enabled, this]
  · simp [enabled, h1]

/-- `fetch_candidates`: outputs of enabled sources in declared order; `Err` contributes nothing. -/
def fetch {σ C : Type} (order : List σ) (on : σ → Bool) (run : σ → Except String (List C)) :
    List C :=
  (order.filter on).flatMap fun s => match run s with
    | .ok xs => xs
    | .error _ => []

theorem mem_fetch {σ C : Type} {order : List σ} {on : σ → Bool}
    {run : σ → Except String (List C)} {c : C} :
    c ∈ fetch order on run ↔ ∃ s ∈ order, on s ∧ ∃ xs, run s = .ok xs ∧ c ∈ xs := by
  simp only [fetch, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, h3⟩
    split at h3
    · rename_i xs h; exact ⟨s, h1, h2, xs, h, h3⟩
    · simp at h3
  · rintro ⟨s, h1, h2, xs, h3, h4⟩
    exact ⟨s, ⟨h1, h2⟩, by rw [h3]; exact h4⟩

/-- A failing source is indistinguishable from a disabled one. -/
theorem failed_source_is_absent {σ C : Type} [DecidableEq σ] (order : List σ) (on : σ → Bool)
    (run : σ → Except String (List C)) (s : σ) (e : String) (h : run s = .error e) :
    fetch order on run = fetch order (fun t => on t && t != s) run := by
  unfold fetch
  induction order with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.filter_cons]
    by_cases ht : t = s
    · subst ht
      cases on t <;> simp [h, ih]
    · have : (t != s) = true := by simpa using ht
      simp only [this, Bool.and_true]
      split <;> simp [ih]

/-- Items keep their source's order, and an earlier source precedes a later one. -/
theorem fetch_append {σ C : Type} (a b : List σ) (on : σ → Bool)
    (run : σ → Except String (List C)) :
    fetch (a ++ b) on run = fetch a on run ++ fetch b on run := by
  simp [fetch, List.filter_append, List.flatMap_append]

/-- One hydrator: `run` sees the candidates as they were before the stage; `none` is `Err`. -/
structure Hydrator (C : Type) where
  run : List C → List (Option C)
  update : C → C → C

/-- `checked_len`: a reply of the wrong length counts as a failure for every candidate. -/
def checkedLen {C : Type} (n : Nat) (xs : List (Option C)) : List (Option C) :=
  if xs.length = n then xs else List.replicate n none

def applyAll {C : Type} (h : Hydrator C) (cs : List C) (out : List (Option C)) : List C :=
  List.zipWith (fun c o => match o with | none => c | some v => h.update c v) cs out

/-- `run_hydrators`: concurrent fetches from one snapshot, then updates in declared order. -/
def hydrate {C : Type} (hs : List (Hydrator C)) (snapshot : List C) : List C :=
  hs.foldl (fun cs h => applyAll h cs (checkedLen snapshot.length (h.run snapshot))) snapshot

theorem applyAll_length {C : Type} (h : Hydrator C) (cs : List C) (out : List (Option C)) (n : Nat)
    (hc : cs.length = n) : (applyAll h cs (checkedLen n out)).length = n := by
  unfold applyAll checkedLen
  split <;> simp <;> omega

/-- Hydration never adds, drops or reorders a candidate, whatever the clients return. -/
theorem hydrate_preserves {C K : Type} (key : C → K) (hs : List (Hydrator C)) (cs : List C)
    (hk : ∀ h ∈ hs, ∀ c v, key (h.update c v) = key c) :
    (hydrate hs cs).map key = cs.map key := by
  have gen : ∀ (hs : List (Hydrator C)) (acc : List C), (∀ h ∈ hs, ∀ c v, key (h.update c v) = key c) →
      acc.length = cs.length → (hs.foldl (fun a h =>
        applyAll h a (checkedLen cs.length (h.run cs))) acc).map key = acc.map key := by
    intro hs
    induction hs with
    | nil => intro acc _ _; rfl
    | cons h hs ih =>
      intro acc hk hl
      rw [List.foldl_cons, ih _ (fun g hg => hk g (by simp [hg])) (applyAll_length h acc _ _ hl)]
      have hz : ∀ (acc : List C) (out : List (Option C)), acc.length = out.length →
          (applyAll h acc out).map key = acc.map key := by
        intro acc
        induction acc with
        | nil => intro out _; simp [applyAll]
        | cons a acc iha =>
          intro out hl
          cases out with
          | nil => simp at hl
          | cons o out =>
            have := iha out (by simpa using hl)
            simp only [applyAll] at this
            simp only [applyAll, List.zipWith_cons_cons, List.map_cons, this, List.cons.injEq,
              and_true]
            cases o with
            | none => rfl
            | some v => exact hk h (by simp) a v
      refine hz acc _ ?_
      unfold checkedLen
      split
      · omega
      · rw [List.length_replicate, hl]
  exact gen hs cs hk rfl

/-- A hydrator that fails, or answers with the wrong number of results, changes nothing. -/
theorem failed_hydrator_is_identity {C : Type} (h : Hydrator C) (cs : List C)
    (hf : (h.run cs).length ≠ cs.length ∨ ∀ o ∈ h.run cs, o = none) : hydrate [h] cs = cs := by
  have hn : checkedLen cs.length (h.run cs) = List.replicate cs.length none := by
    unfold checkedLen
    split
    · rename_i hl
      rcases hf with hf | hf
      · exact absurd hl hf
      · rw [← hl]; exact List.eq_replicate_iff.2 ⟨rfl, hf⟩
    · rfl
  simp only [hydrate, List.foldl_cons, List.foldl_nil, hn, applyAll]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have : ∀ l : List C, List.zipWith (fun c (o : Option C) => match o with
        | none => c | some v => h.update c v) l (List.replicate l.length none) = l := by
      intro l; induction l with
      | nil => rfl
      | cons a l il => simp [List.replicate_succ, il]
    exact this (c :: cs)

structure Cand where
  id : Nat
  author : Nat := 0
  inNetwork : Bool := false
  replyTo : Option Nat := none
  repostOf : Option Nat := none
  text : String := ""
deriving DecidableEq, Repr

/-- Tweet-entity reply for one post: found, not found, or a client error. -/
inductive Entity where
  | found (author : Nat) (replyTo repostOf : Option Nat) (text : String)
  | missing
  | error

/-- Core-data hydration (core_data_candidate_hydrator.rs:52-73, 160-205). A missing entity is
applied as an empty value, not skipped. -/
def coreData (entity : Nat → Entity) : Hydrator Cand where
  run cs := cs.map fun c => match entity c.id with
    | .found a r s t => some { id := c.id, author := a, replyTo := r, repostOf := s, text := t }
    | .missing => some { id := c.id }
    | .error => none
  update c v := { c with
    author := if c.author = 0 ∧ v.author ≠ 0 then v.author else c.author
    replyTo := v.replyTo, repostOf := v.repostOf, text := v.text }

def inNetwork (viewer : Nat) (followed : List Nat) : Hydrator Cand where
  run cs := cs.map fun c => some { c with
    inNetwork := c.author == viewer || followed.contains c.author }
  update c v := { c with inNetwork := v.inNetwork }

/-- Neither hydrator can change which posts are candidates. -/
theorem core_then_network_keeps_ids (entity : Nat → Entity) (viewer : Nat) (followed : List Nat)
    (cs : List Cand) : (hydrate [coreData entity, inNetwork viewer followed] cs).map Cand.id =
      cs.map Cand.id := by
  apply hydrate_preserves
  intro h hh c v
  rcases List.mem_cons.1 hh with rfl | hh
  · rfl
  · rw [List.mem_singleton] at hh; subst hh; rfl

/-- Exact result for one candidate: `inNetwork` is computed from the author known before the
stage, even though core data is applied first. -/
theorem in_network_uses_snapshot (entity : Nat → Entity) (viewer : Nat) (followed : List Nat)
    (c : Cand) : (hydrate [coreData entity, inNetwork viewer followed] [c]).map Cand.inNetwork =
      [c.author == viewer || followed.contains c.author] := by
  simp only [hydrate, List.foldl_cons, List.foldl_nil, coreData, inNetwork, checkedLen, applyAll]
  cases entity c.id <;> simp

/-- So a source that leaves the author unset yields posts marked out of network even when the
author that core data then fills in is followed. -/
theorem unset_author_marked_out_of_network :
    hydrate [coreData fun _ => .found 7 none none "hi", inNetwork 1 [7]] [{ id := 5 }] =
      [{ id := 5, author := 7, text := "hi", inNetwork := false }] := by decide +kernel

/-- A missing entity clears reply and repost links the source had supplied; an error keeps them. -/
theorem missing_entity_clears_links (c : Cand) :
    hydrate [coreData fun _ => .missing] [c] =
      [{ c with replyTo := none, repostOf := none, text := "" }] ∧
    hydrate [coreData fun _ => .error] [c] = [c] := by
  constructor <;> simp [hydrate, coreData, checkedLen, applyAll]

/-! ### Cached fetches (`CachedFetch::fetch_cached`, hydrator.rs) -/

/-- Write fetched values back into the positions that missed. -/
def fill {V : Type} : List (Option V) → List (Option V) → List (Option V)
  | [], _ => []
  | some v :: vs, fs => some v :: fill vs fs
  | none :: vs, f :: fs => f :: fill vs fs
  | none :: vs, [] => none :: fill vs []

def fetchCached {C K V : Type} (existing : C → Option V) (key : C → K) (cache : K → Option V)
    (client : List C → List (Option V)) (cs : List C) : Except String (List (Option V)) :=
  let known := cs.map fun c => (existing c).or (cache (key c))
  let misses := cs.filter fun c => ((existing c).or (cache (key c))).isNone
  let got := client misses
  if misses = [] then .ok known
  else if got.length = misses.length then .ok (fill known got) else .error "length_mismatch"

/-- Caching is invisible: if carried and cached values agree with the client, the result is what
the client alone would have given, position by position. -/
theorem fetchCached_transparent {C K V : Type} [DecidableEq C] (existing : C → Option V)
    (key : C → K) (cache : K → Option V) (truth : C → Option V)
    (he : ∀ c v, existing c = some v → truth c = some v)
    (hc : ∀ c v, cache (key c) = some v → truth c = some v) (cs : List C) :
    fetchCached existing key cache (List.map truth) cs = .ok (cs.map truth) := by
  have hk : ∀ c v, (existing c).or (cache (key c)) = some v → truth c = some v := by
    intro c v h
    cases hx : existing c with
    | none => rw [hx, Option.none_or] at h; exact hc c v h
    | some w => rw [hx, Option.some_or] at h; exact he c v (hx.trans h)
  have hf : fill (cs.map fun c => (existing c).or (cache (key c)))
      ((cs.filter fun c => ((existing c).or (cache (key c))).isNone).map truth) = cs.map truth := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases hx : (existing c).or (cache (key c)) with
      | none =>
        rw [List.filter_cons_of_pos (by rw [hx]; rfl)]
        simp only [List.map_cons, hx, fill, ih]
      | some v =>
        rw [List.filter_cons_of_neg (by rw [hx]; simp)]
        simp only [List.map_cons, hx, fill, ih, hk c v hx]
  unfold fetchCached
  simp only
  split
  · rename_i h; rw [h] at hf
    have hall : ∀ c ∈ cs, (existing c).or (cache (key c)) = truth c := by
      intro c hcm
      cases hx : (existing c).or (cache (key c)) with
      | none =>
        have : c ∈ cs.filter fun c => ((existing c).or (cache (key c))).isNone :=
          List.mem_filter.2 ⟨hcm, by simp [hx]⟩
        rw [h] at this; simp at this
      | some v => exact (hk c v hx).symm
    rw [List.map_congr_left hall]
  · rw [ite_eq_left (List.length_map ..), hf]

/-- `seen_post_exclusions` (phoenix_source.rs:73-103): sent with the request when the parameter
is on. Impressed posts are listed only when no bloom filter carries them. -/
def exclusions (on : Bool) (seen served impressed : List Nat) (bloomEmpty : Bool) : List Nat :=
  if on then dedupBy id [] ((seen ++ served ++ if bloomEmpty then impressed else []).mergeSort)
  else []

theorem mem_exclusions {on : Bool} {seen served impressed : List Nat} {b : Bool} {p : Nat} :
    p ∈ exclusions on seen served impressed b ↔
      on ∧ (p ∈ seen ∨ p ∈ served ∨ b ∧ p ∈ impressed) := by
  have h := dedupBy_keys id [] ((seen ++ served ++ if b then impressed else []).mergeSort) p
  simp only [List.map_id_fun, id_eq, List.mem_mergeSort, List.mem_append, List.not_mem_nil,
    not_false_eq_true, and_true] at h
  unfold exclusions
  cases on
  · simp
  · simp only [ite_true, true_and, h]; cases b <;> simp [or_assoc]

/-- `popular_posts`: the limit is applied before posts already seen are removed, so seen posts
use up places. -/
def popular (limit : Nat) (seen posts : List Nat) : List Nat :=
  (posts.take limit).filter fun p => !seen.contains p

theorem popular_can_be_empty {limit : Nat} {seen posts : List Nat}
    (h : ∀ p ∈ posts.take limit, p ∈ seen) : popular limit seen posts = [] := by
  unfold popular; rw [List.filter_eq_nil_iff]; intro p hp; simpa using h p hp
end Pipeline

/-! ## phoenix-rankall and its Strato triggers -/
namespace RankAll

/-- The nine engagement counters as one vector; `EngagementCounts::merge` is fieldwise `max`. -/
abbrev Counts := Fin 9 → Int
def merge (a b : Counts) : Counts := fun i => max (a i) (b i)

theorem merge_comm (a b : Counts) : merge a b = merge b a := by funext i; simp only [merge]; omega
theorem merge_assoc (a b c : Counts) : merge (merge a b) c = merge a (merge b c) := by
  funext i; simp only [merge]; omega
theorem merge_self (a : Counts) : merge a a = a := by funext i; simp only [merge]; omega

/-- Each stored counter is the largest value ever delivered for the post. -/
theorem fold_merge_spec (start : Counts) (events : List Counts) (i : Fin 9) :
    start i ≤ events.foldl merge start i ∧ (∀ e ∈ events, e i ≤ events.foldl merge start i) ∧
    (events.foldl merge start i = start i ∨ ∃ e ∈ events, events.foldl merge start i = e i) := by
  induction events generalizing start with
  | nil => simp
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := ih (merge start e)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    simp only [merge] at h1 h3
    refine ⟨by omega, ⟨by omega, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rcases Int.le_total (start i) (e i) with h | h
      · exact .inr (.inl (by omega))
      · exact .inl (by omega)
    · exact .inr (.inr h3)

/-- Counters are therefore insensitive to delivery order and to redelivery. -/
theorem counts_order_free (start : Counts) {xs ys : List Counts} (h : ∀ e, e ∈ xs ↔ e ∈ ys) :
    xs.foldl merge start = ys.foldl merge start := by
  funext i
  obtain ⟨a1, a2, a3⟩ := fold_merge_spec start xs i
  obtain ⟨b1, b2, b3⟩ := fold_merge_spec start ys i
  apply Int.le_antisymm
  · rcases a3 with a3 | ⟨e, he, a3⟩
    · omega
    · have := b2 e ((h e).1 he); omega
  · rcases b3 with b3 | ⟨e, he, b3⟩
    · omega
    · have := a2 e ((h e).2 he); omega

/-- `StoredValue` for the core and SID pipelines. Merging replaces (base.rs:63-71). -/
structure SidValue where
  author : Nat
  codes : List Int
deriving DecidableEq, Repr

def mergeSid (_ incoming : SidValue) : SidValue := incoming
def sidMissing (v : SidValue) : Bool := v.codes == [] || v.codes.head? == some (-1)

/-- The dumped row: the codes if there are exactly `levels`, else a sentinel (base.rs:848-885). -/
def dumpCodes (levels : Nat) (v : SidValue) : List Int :=
  if v.codes.length = levels then v.codes else List.replicate levels (-1)

/-- A row without a SID is written to the snapshot but can never enter the retrieval index. -/
theorem missing_sid_not_indexed (v : SidValue) (h : sidMissing v) :
    Sid.packFull (dumpCodes Sid.levels v) = none := by
  unfold Sid.packFull
  rw [ite_eq_right]
  rintro ⟨-, hv⟩
  have hs : (List.replicate Sid.levels (-1 : Int)).all Sid.validCode = false := by decide
  unfold dumpCodes at hv
  split at hv
  · rename_i hl
    simp only [sidMissing, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h] at hl; simp [Sid.levels] at hl
    · cases hc : v.codes with
      | nil => rw [hc] at h; simp at h
      | cons a l =>
        rw [hc] at h hv
        have : a = -1 := by simpa using h
        subst this; simp [Sid.validCode] at hv
  · rw [hs] at hv; simp at hv

/-- A redelivered event whose SID lookup failed overwrites a good SID, and the post leaves the
index until a backfill finds it again. -/
theorem sid_regresses_on_redelivery (author : Nat) (old : SidValue) :
    sidMissing (mergeSid old ⟨author, []⟩) ∧
    Sid.packFull (dumpCodes Sid.levels (mergeSid old ⟨author, []⟩)) = none :=
  ⟨rfl, missing_sid_not_indexed _ rfl⟩

/-! ### Windows (`dump_all_windows`, base.rs:421-551) -/

structure Window where
  /-- Snowflake cutoffs at dump time: retention, minimum age, and minimum age plus 6h slack. -/
  retention : Nat
  minAge : Option Nat := none
  prefloor : Nat := 0
  excluded : List Nat := []
  required : Option (List Nat) := none

/-- IDs that survive the exclude list, the require list and retention. -/
def kept (w : Window) (ids : List Nat) : List Nat :=
  ids.filter fun i => !w.excluded.contains i && (w.required.all fun r => r.contains i) &&
    decide (w.retention ≤ i)

/-- The published file, sorted by ID, and the side file of posts too young to publish. -/
def publicFile (w : Window) (ids : List Nat) : List Nat :=
  ((kept w ids).filter fun i => w.minAge.all fun c => decide (i < c)).mergeSort
def prefloorFile (w : Window) (ids : List Nat) : List Nat :=
  ((kept w ids).filter fun i => w.minAge.any fun _ => decide (w.prefloor ≤ i)).mergeSort

theorem publicFile_spec (w : Window) {ids : List Nat} (hn : ids.Nodup) :
    (publicFile w ids).Pairwise (· < ·) ∧
    ∀ i, i ∈ publicFile w ids ↔ i ∈ ids ∧ i ∉ w.excluded ∧ (∀ r, w.required = some r → i ∈ r) ∧
      w.retention ≤ i ∧ ∀ c, w.minAge = some c → i < c := by
  constructor
  · have h1 := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((kept w ids).filter fun i => w.minAge.all fun c => decide (i < c))
    have h2 : (publicFile w ids).Nodup := (List.mergeSort_perm ..).nodup_iff.2
      (hn.sublist (List.filter_sublist.trans List.filter_sublist))
    exact (h1.and h2).imp (by intro a b h; have := h.1; have := h.2; simp at *; omega)
  · intro i
    simp only [publicFile, kept, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Option.all_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩

/-- Nothing held in memory is lost by a restart: the two files together are the kept set. -/
theorem restart_lossless (w : Window) (ids : List Nat) (h : ∀ c, w.minAge = some c → w.prefloor ≤ c)
    (i : Nat) : i ∈ publicFile w ids ++ prefloorFile w ids ↔ i ∈ kept w ids := by
  simp only [publicFile, prefloorFile, List.mem_append, List.mem_mergeSort]
  rw [List.mem_filter, List.mem_filter]
  cases hm : w.minAge with
  | none => simp
  | some c =>
    have := h c hm
    simp only [Option.all_some, Option.any_some, decide_eq_true_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hk
      by_cases hc : i < c
      · exact .inl ⟨hk, hc⟩
      · exact .inr ⟨hk, by omega⟩

/-! ### Offset commits (pipeline/mod.rs:92-106, base.rs:586-776, consumer/kafka.rs:112-138) -/

/-- Events are numbered by arrival. `snap` is how many had arrived when the running dump took its
snapshot, `durable` how many the last finished dump covers, `committed` what a restart skips. -/
structure Offsets where
  received : Nat := 0
  snap : Nat := 0
  durable : Nat := 0
  committed : Nat := 0
  flag : Bool := false
deriving DecidableEq, Repr

inductive Op where
  | poll | dumpStart | dumpEnd | commit
deriving DecidableEq

/-- `commit` acknowledges the most recently polled batch, not the snapshot that was dumped. -/
def offsetStep (s : Offsets) : Op → Offsets
  | .poll => { s with received := s.received + 1 }
  | .dumpStart => { s with snap := s.received }
  | .dumpEnd => { s with durable := s.snap, flag := true }
  | .commit => if s.flag then { s with committed := s.received, flag := false } else s

/-- A batch polled while a dump is running is acknowledged when that dump finishes although no
file contains it. A crash before the next dump then skips it. -/
theorem commit_can_outrun_dump :
    let s := [Op.poll, .dumpStart, .poll, .dumpEnd, .commit].foldl offsetStep {}
    s.durable = 1 ∧ s.committed = 2 := by decide +kernel

/-- Committing the snapshot position instead would keep acknowledged ≤ durable in every run. -/
def safeStep (s : Offsets) : Op → Offsets
  | .commit => if s.flag then { s with committed := s.durable, flag := false } else s
  | op => offsetStep s op

theorem safe_commit (ops : List Op) (s : Offsets)
    (h : s.committed ≤ s.durable ∧ s.durable ≤ s.snap ∧ s.snap ≤ s.received) :
    (ops.foldl safeStep s).committed ≤ (ops.foldl safeStep s).durable := by
  induction ops generalizing s with
  | nil => exact h.1
  | cons op ops ih =>
    apply ih
    cases op <;> simp only [safeStep, offsetStep]
    · omega
    · omega
    · omega
    · split
      · dsimp only; omega
      · omega

/-! ### Favourite-count triggers (eventProcessing.strato, favoriteEventProcessor.strato) -/

/-- `nextPowerOfTwo`, in exact arithmetic. -/
def nextPower (count : Nat) : Nat := if count = 0 then 2 else 2 ^ (count.log2 + 1)

theorem nextPower_bounds (count : Nat) (h : 0 < count) :
    count < nextPower count ∧ nextPower count ≤ 2 * count := by
  unfold nextPower
  rw [ite_eq_right (by omega)]
  refine ⟨Nat.lt_log2_self, ?_⟩
  have := Nat.log2_self_le (n := count) (by omega)
  rw [Nat.pow_succ]; omega

structure Trigger where
  next : Nat
  last : Int
  first : Int

/-- `checkCachedTweetNewFavEventShouldTrigger`, times in milliseconds. -/
def shouldTrigger (now : Int) (count : Nat) (created : Option Int) (t : Trigger) : Bool :=
  decide (¬(now - t.first > 48 * 3600000) ∧ ¬(now - created.getD 0 ≥ 49 * 3600000) ∧
    count ≥ t.next ∧ count < 2 ^ 30 ∧ ¬(now - t.last < 60000))

/-- A post whose creation time is missing counts as 49 hours old, so it never re-triggers. -/
theorem missing_creation_never_triggers {now : Int} (h : 49 * 3600000 ≤ now) (count : Nat)
    (t : Trigger) : shouldTrigger now count none t = false := by
  simp only [shouldTrigger, Option.getD_none, decide_eq_false_iff_not]; omega

/-- Successive accepted counts for one cached post. Each acceptance raises the bar to
`nextPower`, so indexing requests for a post are logarithmic in its favourites: at most 30. -/
theorem trigger_count_bound : ∀ (counts : List Nat) (m : Nat), m ≤ 30 →
    (∀ c ∈ counts, c < 2 ^ 30) → (∀ c ∈ counts.head?, c = 0 ∧ m = 0 ∨ 2 ^ m ≤ c) →
    counts.Pairwise (fun a b => nextPower a ≤ b) → counts.length ≤ 30 - m
  | [], _, _, _, _, _ => by simp
  | c :: cs, m, hm, hb, hh, hp => by
    rw [List.pairwise_cons] at hp
    have hc := hb c (by simp)
    have hlt : m < 30 := by
      rcases hh c (by simp) with ⟨-, h⟩ | h
      · omega
      · exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt h hc)
    have hn : 2 ^ (m + 1) ≤ nextPower c := by
      unfold nextPower
      split
      · rename_i h0
        rcases hh c (by simp) with ⟨-, h⟩ | h
        · subst h; decide
        · have : 0 < 2 ^ m := Nat.pow_pos (by decide)
          omega
      · rename_i h0
        rcases hh c (by simp) with ⟨h, -⟩ | h
        · exact absurd h h0
        · exact Nat.pow_le_pow_right (by decide) (by have := (Nat.le_log2 h0).2 h; omega)
    have := trigger_count_bound cs (m + 1) (by omega) (fun d hd => hb d (by simp [hd]))
      (fun d hd => .inr (Nat.le_trans hn (hp.1 d (List.mem_of_mem_head? hd)))) hp.2
    simp only [List.length_cons]; omega

/-! ### Which indexes a post enters (phoenixRankAllCandidateProcessor.strato) -/

structure PostFacts where
  community : Bool := false
  repost : Bool := false
  reply : Bool := false
  selfReply : Bool := false
  adult : Bool := false
  /-- `shouldDropPostByVF` -/
  vfDrop : Bool := false
  video : Bool := false
  favs : Nat := 1
deriving DecidableEq

/-- Home-relevant index names written for a favourite event. Topic, imagine and AI-video indexes
need annotation lookups and are left out. -/
def favIndexes (p : PostFacts) : List String :=
  (if !p.community && !p.repost && decide (1 ≤ p.favs) then ["search_unfiltered"] else []) ++
  if p.community then []
  else if p.reply then
    if p.selfReply || p.vfDrop || p.adult then []
    else "1fav_reply" :: if 32 ≤ p.favs then ["32fav_reply"] else []
  else if p.repost then []
  else if p.vfDrop || p.adult then if p.video && p.adult then ["nsfw_video"] else []
  else ["1fav"] ++ (if 32 ≤ p.favs then ["32fav"] else []) ++
    if p.video then ["video", "1fav_video"] else []

theorem home_index_iff (p : PostFacts) : "1fav" ∈ favIndexes p ↔
    p.community = false ∧ p.reply = false ∧ p.repost = false ∧ p.vfDrop = false ∧ p.adult = false := by
  obtain ⟨a, b, c, d, e, f, g, n⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    simp [favIndexes] <;> (repeat' split) <;> simp

/-- The adult-video branch does not re-check visibility filtering, so a post visibility rules
would drop still enters `nsfw_video`; and `search_unfiltered` is written before either check. -/
theorem vf_drop_is_not_global :
    favIndexes { vfDrop := true, adult := true, video := true } =
      ["search_unfiltered", "nsfw_video"] := by decide +kernel
end RankAll

end ForYou.Retrieval
