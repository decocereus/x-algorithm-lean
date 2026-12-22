import ReplyProof.Model

/-!
What the lists of `hydrate` contain, said without its steps.
-/
namespace ReplyProof

theorem mem_insertSorted {a x : Int} {as : List Int} : x ∈ insertSorted a as ↔ x = a ∨ x ∈ as := by
  induction as with
  | nil => simp [insertSorted]
  | cons b as ih =>
    unfold insertSorted
    split
    · simp
    · simp only [List.mem_cons, ih]; grind

theorem mem_sortInts {x : Int} {as : List Int} : x ∈ sortInts as ↔ x ∈ as := by
  induction as with
  | nil => simp [sortInts]
  | cons a as ih => simp only [sortInts, List.foldr_cons] at *; rw [mem_insertSorted, ih, List.mem_cons]

theorem insertSorted_sorted {a : Int} {as : List Int} (h : as.Pairwise (· ≤ ·)) : (insertSorted a as).Pairwise (· ≤ ·) := by
  induction as with
  | nil => simp [insertSorted]
  | cons b as ih =>
    unfold insertSorted
    rw [List.pairwise_cons] at h
    split
    · next l =>
      refine .cons (fun c m => ?_) (.cons h.1 h.2)
      rcases List.mem_cons.mp m with rfl | m
      · exact l
      · exact Int.le_trans l (h.1 c m)
    · next l =>
      refine .cons (fun c m => ?_) (ih h.2)
      rcases mem_insertSorted.mp m with rfl | m
      · omega
      · exact h.1 c m

theorem sortInts_sorted (as : List Int) : (sortInts as).Pairwise (· ≤ ·) := by
  induction as with
  | nil => simp [sortInts]
  | cons a as ih => exact insertSorted_sorted ih

theorem mem_dedup {x : Int} {as : List Int} : x ∈ dedup as ↔ x ∈ as := by
  induction as with
  | nil => simp [dedup]
  | cons a as ih =>
    unfold dedup
    rw [List.mem_cons, ← ih]
    split
    · next b bs e =>
      rw [e]
      by_cases h : a = b
      · subst h; rw [ite_eq_left rfl]; simp
      · rw [ite_eq_right h, List.mem_cons]
    · next e => rw [e]; simp

theorem dedup_ascending {as : List Int} (h : as.Pairwise (· ≤ ·)) : (dedup as).Pairwise (· < ·) := by
  induction as with
  | nil => simp [dedup]
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    have up := ih h.2
    have low : ∀ c ∈ dedup as, a ≤ c := fun c m => h.1 c (mem_dedup.mp m)
    unfold dedup
    split
    · next b bs e =>
      rw [e] at up low
      split
      · exact up
      · next n =>
        refine .cons (fun c m => ?_) up
        have l := low b (by simp)
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := (List.pairwise_cons.mp up).1 c m; omega
    · simp

/-- **Whose faces.** The authors of replies to the post, but no excluded one and not its own author. -/
theorem mem_others {ex : List Int} {rs : List Reply} {c : Seen} {x : Int} :
    x ∈ othersOf ex rs c ↔ x ∉ ex ∧ x ≠ c.author ∧ ∃ r ∈ rs, r.author = x ∧ r.target = c.tweet := by
  unfold othersOf authorsOf
  simp only [List.mem_filter, mem_dedup, mem_sortInts, List.mem_map, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨r, ⟨m, n, t⟩, rfl⟩, k⟩
    exact ⟨by simpa using n, k, r, m, rfl, t⟩
  · rintro ⟨n, k, r, m, rfl, t⟩
    exact ⟨⟨r, ⟨m, by simpa using n, t⟩, rfl⟩, k⟩

/-- Ascending, so each once. -/
theorem others_ascending (ex : List Int) (rs : List Reply) (c : Seen) : (othersOf ex rs c).Pairwise (· < ·) :=
  (dedup_ascending (sortInts_sorted _)).filter _

/-! ### Every id is a `u64` -/

/-- `n` is a `u64`. -/
def IsU64 (n : Int) : Prop := 0 ≤ n ∧ n < two64

theorem u64_is (n : Int) : IsU64 (u64 n) := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

theorem natural_is {o : Option Int} {n : Int} (h : o.bind natural = some n) : IsU64 n := by
  obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.mp h
  unfold natural at h
  split at h
  · next k => injection h with h; exact h ▸ k
  · cases h

/-- `source` saves only `u64` authors. -/
theorem replies_are {ps : List Light} {r : Reply} (m : r ∈ repliesOf ps) : IsU64 r.author := by
  obtain ⟨p, -, e⟩ := List.mem_filterMap.mp m
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
  exact u64_is _

/-- The slots that the posts before `i` took. -/
def slotsBefore (min : Int) (ex : List Int) (rs : List Reply) (cs : List Seen) (i : Nat) : Nat := (cs.take i).countP (eligible min ex rs)

/-- **One post.** It gets the first three of these authors if it is a root post with at least `min` of them and fewer than
`max` such posts came before it. Else it gets an empty list. -/
theorem faces_at (min max : Int) (ex : List Int) (rs : List Reply) (cs : List Seen) (used : Int) (i : Nat) :
    (faces min max ex rs used cs)[i]? = cs[i]?.map fun c =>
      if eligible min ex rs c ∧ used + slotsBefore min ex rs cs i < max then (othersOf ex rs c).take 3 else [] := by
  induction cs generalizing used i with
  | nil => simp [faces]
  | cons c cs ih =>
    have grow : ∀ i : Nat, slotsBefore min ex rs (c :: cs) (i + 1) = slotsBefore min ex rs cs i + if eligible min ex rs c then 1 else 0 := fun i => by
      simp [slotsBefore, List.countP_cons]
    unfold faces
    cases i with
    | zero =>
      have z : slotsBefore min ex rs (c :: cs) 0 = 0 := by simp [slotsBefore]
      by_cases h : eligible min ex rs c ∧ used < max
      · rw [ite_eq_left h]; simp [z, h]
      · rw [ite_eq_right h]; simpa [z] using fun a b => absurd ⟨a, b⟩ h
    | succ i =>
      simp only [grow]
      by_cases h : eligible min ex rs c ∧ used < max
      · rw [ite_eq_left h, List.getElem?_cons_succ, ih, List.getElem?_cons_succ]
        simp only [h.1, ite_true, Int.natCast_add, Int.natCast_one, Int.add_assoc, Int.add_comm 1]
      · rw [ite_eq_right h, List.getElem?_cons_succ, ih, List.getElem?_cons_succ]
        by_cases e : eligible min ex rs c = true
        · have m : max ≤ used := by simp [e] at h; exact h
          have n1 : ¬ used + (slotsBefore min ex rs cs i : Int) < max := by omega
          have n2 : ¬ used + ((slotsBefore min ex rs cs i : Int) + 1) < max := by omega
          simp [e, n1, n2]
        · simp [e]

/-- The lists hold authors of the replies, so ids of the same type. -/
theorem faces_are {min max : Int} {ex : List Int} {rs : List Reply} (h : ∀ r ∈ rs, IsU64 r.author) {cs : List Seen} {used : Int} {ids : List Int}
    (m : ids ∈ faces min max ex rs used cs) : ∀ x ∈ ids, IsU64 x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
  rw [faces_at] at hi
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hi
  intro x hx
  split at hx
  · obtain ⟨-, -, r, mr, rfl, -⟩ := mem_others.mp (List.mem_of_mem_take hx)
    exact h r mr
  · cases hx

theorem faces_length (min max : Int) (ex : List Int) (rs : List Reply) (cs : List Seen) (used : Int) :
    (faces min max ex rs used cs).length = cs.length := by
  induction cs generalizing used with
  | nil => rfl
  | cons c cs ih => unfold faces; split <;> simp [ih]

/-- **An empty cell shows nobody.** Also with a minimum of 0, where every root post takes a slot. -/
theorem faces_of_none (min max : Int) (ex : List Int) (cs : List Seen) (used : Int) : faces min max ex [] used cs = cs.map fun _ => [] := by
  have o : ∀ c, othersOf ex [] c = [] := fun c => by simp [othersOf, authorsOf, sortInts, dedup]
  induction cs generalizing used with
  | nil => rfl
  | cons c cs ih => unfold faces; simp only [o, ih]; split <;> rfl

/-- **A limit of 0 shows nobody.** -/
theorem faces_of_zero (min max : Int) (h : max ≤ 0) (ex : List Int) (rs : List Reply) (cs : List Seen) : faces min max ex rs 0 cs = cs.map fun _ => [] := by
  refine List.ext_getElem? fun i => ?_
  rw [faces_at, List.getElem?_map]
  refine congrArg (fun f => Option.map f cs[i]?) (funext fun c => ?_)
  exact ite_eq_right fun ⟨_, l⟩ => by omega

/-- **At most `max` posts show someone.** -/
theorem faces_count (min max : Int) (ex : List Int) (rs : List Reply) (cs : List Seen) (used : Int) :
    ((faces min max ex rs used cs).countP (· ≠ []) : Int) ≤ Max.max 0 (max - used) := by
  induction cs generalizing used with
  | nil => simp [faces]; omega
  | cons c cs ih =>
    unfold faces
    split
    · next h =>
      have := ih (used + 1)
      rw [List.countP_cons]
      split <;> omega
    · have := ih used
      simpa [List.countP_cons] using this

end ReplyProof
