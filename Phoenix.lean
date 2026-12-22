import Std

/-!
Phoenix ranking at xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122.
Token layout, the attention kernels' key schedules, the transformer forward
pass, the masked losses and the sparse embedding step. Parameters are arbitrary.

Forward-pass arithmetic is an interface (`Arith`), so nothing here assumes that
addition is associative or that softmax is computed exactly. `Laws` lists the
facts used. Loss and optimizer sections use exact rationals.
Source map, assumptions and gaps: notes/Phoenix.md.
-/
namespace Phoenix
set_option maxHeartbeats 1000000

/-! ## Token layout. recsys_model.py:495-511, 3151-3288 -/

-- attention_segment_ids. 1 history or user, -1 candidate, 0 padding.
def segmentIds (valid : Nat → Bool) (start : Nat) (attendPadded : Bool) (i : Nat) : Int :=
  let cand := decide (start ≤ i)
  if valid i || (attendPadded && !cand) then (if cand then -1 else 1) else 0

def WellFormed (seg : Nat → Int) : Prop := ∀ i, seg i = 1 ∨ seg i = 0 ∨ seg i = -1

theorem segmentIds_wf (v : Nat → Bool) (s : Nat) (p : Bool) : WellFormed (segmentIds v s p) := by
  intro i; simp only [segmentIds]; split <;> (try split) <;> simp

theorem history_iff (v : Nat → Bool) (s i : Nat) :
    segmentIds v s false i = 1 ↔ i < s ∧ v i = true := by
  simp only [segmentIds]; by_cases h : s ≤ i <;> cases v i <;> simp [h] <;> omega

theorem candidate_iff (v : Nat → Bool) (s i : Nat) (p : Bool) :
    segmentIds v s p i = -1 ↔ s ≤ i ∧ v i = true := by
  simp only [segmentIds]; by_cases h : s ≤ i <;> cases v i <;> cases p <;> simp [h]

-- pad_to_next_128_multiple
def paddedLen (n : Nat) : Nat := (n + 127) / 128 * 128

theorem paddedLen_spec (n : Nat) :
    128 ∣ paddedLen n ∧ n ≤ paddedLen n ∧ paddedLen n < n + 128 := by
  unfold paddedLen; omega

def historyLen (valid : Nat → Bool) (pre start : Nat) : Nat :=
  ((List.range start).filter fun i => decide (pre ≤ i) && valid i).length

-- right_anchored_rope_positions, first coordinate
def ropePos (valid : Nat → Bool) (pre start i : Nat) : Nat :=
  if valid i then
    if start ≤ i then start
    else if pre ≤ i then start - historyLen valid pre start + i - pre
    else i
  else 0

-- Valid events are stored first, padding after. The t-th most recent event
-- has the same position whatever the history length.
theorem recency_position (v : Nat → Bool) (pre start t : Nat) (ht : t < historyLen v pre start)
    (hlen : pre + historyLen v pre start ≤ start)
    (hv : v (pre + historyLen v pre start - 1 - t) = true) :
    ropePos v pre start (pre + historyLen v pre start - 1 - t) = start - 1 - t := by
  simp only [ropePos, hv, ite_true]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem candidate_position (v : Nat → Bool) (pre start i : Nat) (h : start ≤ i) (hv : v i = true) :
    ropePos v pre start i = start := by simp [ropePos, h, hv]

/-! ## Attention kernels: which keys does a query read?

A row is the list of key blocks a query visits, each key tagged with its mask
bit. pallas/ranker_attention_v2.py:33-190 (training), :193-324 (inference). -/

abbrev Row := List (List (Nat × Bool))

-- What survives the mask, block by block.
def vis (r : Row) : List (List Nat) := r.map fun b => (b.filter (·.2)).map Prod.fst

def blockHas (seg : Nat → Int) (B b : Nat) (s : Int) : Bool :=
  (List.range B).any fun r => seg (b * B + r) == s

-- compute_last_history_block_idx + 1
def hub (seg : Nat → Int) (B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if blockHas seg B n 1 then n+1 else hub seg B n

-- history_upper_bound. State code 4 is a block of padding alone.
def upper (seg : Nat → Int) (B nb i : Nat) : Nat :=
  if blockHas seg B (i/B) 1 || blockHas seg B (i/B) (-1) then hub seg B nb else 0

def trainMask (seg : Nat → Int) (i j : Nat) : Bool := seg i != 0 && (seg j == 1 || i == j)

def block (B b : Nat) : List Nat := (List.range B).map (b * B + ·)

def visited (seg : Nat → Int) (B nb i : Nat) : List Nat :=
  List.range (upper seg B nb i) ++
    if upper seg B nb i ≤ i/B && blockHas seg B (i/B) (-1) then [i/B] else []

-- mha_forward_kernel
def trainRow (seg : Nat → Int) (B nb i : Nat) : Row :=
  (visited seg B nb i).map fun b => (block B b).map fun j => (j, trainMask seg i j)

-- mha_forward_kernel_inference. The history loop checks the query's segment
-- and never loads the key's. The candidate loop reads the diagonal.
def inferRow (seg : Nat → Int) (B nb i : Nat) : Row :=
  ((List.range (upper seg B nb i)).map fun b => (block B b).map fun j => (j, seg i != 0)) ++
    if upper seg B nb i ≤ i/B && blockHas seg B (i/B) (-1) then [[(i, seg i != 0)]] else []

-- ranker_attention_fa3.py:1280-1460 with the bound built in recsys_attention.py:104-117.
-- No segment IDs reach this path. Every token at or after `start` is a candidate.
def fa3Row (start B i : Nat) : Row :=
  ((List.range ((start + B - 1) / B)).map fun b => (block B b).map fun j => (j, true)) ++
    if start ≤ i then [[(i, true)]] else []

theorem mem_block {B b j : Nat} (hB : 0 < B) : j ∈ block B b ↔ j / B = b := by
  simp only [block, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hr]; rfl
  · rintro rfl
    exact ⟨j % B, Nat.mod_lt _ hB, by rw [Nat.mul_comm]; exact Nat.div_add_mod j B⟩

theorem blockHas_iff {seg : Nat → Int} {B b : Nat} {s : Int} (hB : 0 < B) :
    blockHas seg B b s = true ↔ ∃ j, j / B = b ∧ seg j = s := by
  constructor
  · intro h
    obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h
    exact ⟨b * B + r, (mem_block hB).mp (List.mem_map.mpr ⟨r, hr, rfl⟩), by simpa using e⟩
  · rintro ⟨j, hj, e⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((mem_block hB).mpr hj)
    exact List.any_eq_true.mpr ⟨r, hr, by simpa using e⟩

theorem hub_le (seg : Nat → Int) (B n : Nat) : hub seg B n ≤ n := by
  induction n with
  | zero => simp [hub]
  | succ n ih => rw [hub]; split <;> omega

-- The block skipping loses no history key.
theorem history_below_hub {seg : Nat → Int} {B n j : Nat} (hB : 0 < B) (h : seg j = 1)
    (hn : j / B < n) : j / B < hub seg B n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hub]; split
    · omega
    · rename_i hf
      apply ih
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | h'
      · exact h'
      · exact absurd ((blockHas_iff hB).mpr ⟨j, h', h⟩) hf

theorem hub_witness {seg : Nat → Int} {B n : Nat} (hB : 0 < B) (h : 0 < hub seg B n) :
    ∃ j, j / B + 1 = hub seg B n ∧ seg j = 1 := by
  induction n with
  | zero => simp [hub] at h
  | succ n ih =>
    rw [hub] at h ⊢; split
    · rename_i hf; obtain ⟨j, hj, e⟩ := (blockHas_iff hB).mp hf; exact ⟨j, by omega, e⟩
    · rename_i hf; rw [ite_eq_right hf] at h; exact ih h

theorem blockHas_congr {seg seg' : Nat → Int} {B b : Nat} {s : Int} (hB : 0 < B)
    (h : ∀ j, j / B = b → (seg j = s ↔ seg' j = s)) : blockHas seg B b s = blockHas seg' B b s := by
  rw [Bool.eq_iff_iff, blockHas_iff hB, blockHas_iff hB]
  exact ⟨fun ⟨j, a, e⟩ => ⟨j, a, (h j a).mp e⟩, fun ⟨j, a, e⟩ => ⟨j, a, (h j a).mpr e⟩⟩

theorem hub_congr {seg seg' : Nat → Int} {B : Nat} (hB : 0 < B)
    (h : ∀ j, seg j = 1 ↔ seg' j = 1) (n : Nat) : hub seg B n = hub seg' B n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hub, hub, ih, blockHas_congr hB fun j _ => h j]

-- When history ends on a block boundary, no candidate shares a history block.
theorem hub_aligned {seg : Nat → Int} {B n start : Nat} (hB : 0 < B) (hd : B ∣ start)
    (hs : ∀ j, seg j = 1 → j < start) : hub seg B n * B ≤ start := by
  rcases Nat.eq_zero_or_pos (hub seg B n) with h0 | h0
  · simp [h0]
  · obtain ⟨j, hj, e⟩ := hub_witness hB h0
    obtain ⟨q, rfl⟩ := hd
    have : j / B < q := Nat.div_lt_of_lt_mul (hs j e)
    rw [← hj, Nat.mul_comm]; exact Nat.mul_le_mul_left B this

theorem upper_valid {seg : Nat → Int} {B nb i : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) : upper seg B nb i = hub seg B nb := by
  unfold upper
  rw [ite_eq_left]
  rcases hw i with h | h | h
  · simp [(blockHas_iff hB).mpr ⟨i, rfl, h⟩]
  · exact absurd h hi
  · simp [(blockHas_iff hB).mpr ⟨i, rfl, h⟩]

theorem filter_eq_one {xs : List Nat} (h : xs.Nodup) (i : Nat) (hi : i ∈ xs)
    {p : Nat → Bool} (hp : ∀ j ∈ xs, p j = (i == j)) : xs.filter p = [i] := by
  rw [List.filter_congr hp]
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    have hn := List.nodup_cons.mp h
    by_cases e : i = a
    · subst e
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
      intro b hb; simp; rintro rfl; exact hn.1 hb
    · rw [List.filter_cons_of_neg (by simpa using e)]
      exact ih hn.2 ((List.mem_cons.mp hi).resolve_left e) fun j hj => hp j (List.mem_cons_of_mem _ hj)

theorem block_nodup (B b : Nat) : (block B b).Nodup := by
  unfold block
  exact List.Pairwise.map _ (fun a b h => by omega) List.nodup_range

theorem vis_block (xs : List Nat) (p : Nat → Bool) :
    ((xs.map fun j => (j, p j)).filter (·.2)).map Prod.fst = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.filter_cons]; split <;> simp_all

-- The exact set of keys a valid query uses in the training kernel.
theorem vis_train {seg : Nat → Int} {B nb i : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) (hn : i / B < nb) :
    vis (trainRow seg B nb i) =
      ((List.range (hub seg B nb)).map fun b =>
        (block B b).filter fun j => seg j == 1 || i == j) ++
      if hub seg B nb ≤ i/B then [[i]] else [] := by
  have hz : (seg i != 0) = true := by simpa using hi
  simp only [vis, trainRow, visited, upper_valid hB hw hi, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro b _
    simp only [Function.comp, vis_block, trainMask, hz, Bool.true_and]
  · by_cases h : hub seg B nb ≤ i/B
    · have hc : seg i = -1 := by
        rcases hw i with e | e | e
        · exact absurd (history_below_hub hB e hn) (by omega)
        · exact absurd e hi
        · exact e
      have : blockHas seg B (i/B) (-1) = true := (blockHas_iff hB).mpr ⟨i, rfl, hc⟩
      simp only [h, this, decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
        Function.comp, vis_block]
      rw [filter_eq_one (block_nodup B _) i ((mem_block hB).mpr rfl)]
      intro j hj
      have : ¬ seg j = 1 := fun e => by
        have hj := (mem_block hB).mp hj
        have := history_below_hub (n := nb) hB e (by omega)
        omega
      simp [trainMask, hz, this]
    · simp [h]

theorem vis_infer {seg : Nat → Int} {B nb i : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) (hn : i / B < nb) :
    vis (inferRow seg B nb i) =
      ((List.range (hub seg B nb)).map (block B)) ++ if hub seg B nb ≤ i/B then [[i]] else [] := by
  have hz : (seg i != 0) = true := by simpa using hi
  simp only [vis, inferRow, upper_valid hB hw hi, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro b _
    simp only [Function.comp, hz, vis_block _ (fun _ => true)]
    exact List.filter_eq_self.mpr (by simp)
  · by_cases h : hub seg B nb ≤ i/B
    · have hc : seg i = -1 := by
        rcases hw i with e | e | e
        · exact absurd (history_below_hub hB e hn) (by omega)
        · exact absurd e hi
        · exact e
      have : blockHas seg B (i/B) (-1) = true := (blockHas_iff hB).mpr ⟨i, rfl, hc⟩
      simp [h, this, hz]
    · simp [h]

-- Membership form: the README's mask, for every length and block size.
theorem train_reads_iff {seg : Nat → Int} {B nb i j : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) (hn : i / B < nb) (hj : j / B < nb) :
    (∃ b ∈ vis (trainRow seg B nb i), j ∈ b) ↔ seg j = 1 ∨ j = i := by
  rw [vis_train hB hw hi hn]
  constructor
  · rintro ⟨b, hb, hjb⟩
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      have := (List.mem_filter.mp hjb).2
      simp at this; exact this.imp id Eq.symm
    · split at h <;> simp at h
      subst h; simp at hjb; exact .inr hjb
  · intro h
    by_cases hb : j / B < hub seg B nb
    · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨j/B, List.mem_range.mpr hb, rfl⟩), ?_⟩
      exact List.mem_filter.mpr ⟨(mem_block hB).mpr rfl, by simpa using h.imp id Eq.symm⟩
    · rcases h with h | rfl
      · exact absurd (history_below_hub hB h hj) hb
      · exact ⟨[j], List.mem_append_right _ (by simp [Nat.not_lt.mp hb]), by simp⟩

theorem train_candidates_isolated {seg : Nat → Int} {B nb i j : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (hi : seg i ≠ 0) (hn : i / B < nb) (hj : j / B < nb)
    (hc : seg j = -1) (hne : j ≠ i) : ¬ ∃ b ∈ vis (trainRow seg B nb i), j ∈ b := by
  rw [train_reads_iff hB hw hi hn hj, hc]; simp [hne]

theorem train_ignores_padding {seg : Nat → Int} {B nb i j : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (hi : seg i ≠ 0) (hn : i / B < nb) (hj : j / B < nb)
    (hp : seg j = 0) : ¬ ∃ b ∈ vis (trainRow seg B nb i), j ∈ b := by
  rw [train_reads_iff hB hw hi hn hj, hp]
  rintro (h | rfl)
  · simp at h
  · exact hi hp

-- The inference kernel reads whole blocks up to the last one holding history.
theorem infer_reads_iff {seg : Nat → Int} {B nb i j : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) (hn : i / B < nb) :
    (∃ b ∈ vis (inferRow seg B nb i), j ∈ b) ↔ j / B < hub seg B nb ∨ j = i := by
  rw [vis_infer hB hw hi hn]
  constructor
  · rintro ⟨b, hb, hjb⟩
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact .inl ((mem_block hB).mp hjb ▸ List.mem_range.mp hc)
    · split at h <;> simp at h
      subst h; simp at hjb; exact .inr hjb
  · intro h
    by_cases hb : j / B < hub seg B nb
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨j/B, List.mem_range.mpr hb, rfl⟩),
        (mem_block hB).mpr rfl⟩
    · rcases h with h | rfl
      · exact absurd h hb
      · exact ⟨[j], List.mem_append_right _ (by simp [Nat.not_lt.mp hb]), by simp⟩

-- One valid history token in a candidate's block makes that candidate visible to all.
theorem infer_leak {seg : Nat → Int} {B nb i j t : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) (hn : i / B < nb) (ht : seg t = 1) (htn : t / B < nb)
    (same : j / B = t / B) : ∃ b ∈ vis (inferRow seg B nb i), j ∈ b :=
  (infer_reads_iff hB hw hi hn).mpr (.inl (same ▸ history_below_hub hB ht htn))

-- Exactly when: candidate i reads candidate j if and only if a valid user or
-- history token shares j's block. Any boundary, block size and number of blocks.
theorem infer_reads_candidate_iff {v : Nat → Bool} {start B nb i j : Nat} (hB : 0 < B)
    (vi : v i = true) (hi : start ≤ i) (hn : i / B < nb) (hj : start ≤ j) (hne : j ≠ i) :
    (∃ b ∈ vis (inferRow (segmentIds v start false) B nb i), j ∈ b) ↔
      ∃ t, t < start ∧ v t = true ∧ t / B = j / B := by
  have hw := segmentIds_wf v start false
  have h0 : segmentIds v start false i ≠ 0 := by simp [(candidate_iff v start i false).mpr ⟨hi, vi⟩]
  constructor
  · intro h
    have hlt := ((infer_reads_iff hB hw h0 hn).mp h).resolve_right hne
    obtain ⟨t, ht, e⟩ := hub_witness hB (Nat.zero_lt_of_lt hlt)
    have ⟨a, b⟩ := (history_iff v start t).mp e
    have := Nat.div_le_div_right (c := B) (Nat.le_trans (Nat.le_of_lt a) hj)
    exact ⟨t, a, b, by omega⟩
  · rintro ⟨t, a, b, e⟩
    have := Nat.div_le_div_right (c := B) (Nat.le_trans (Nat.le_of_lt a) hi)
    exact infer_leak hB hw h0 hn ((history_iff v start t).mpr ⟨a, b⟩) (by omega) e.symm

/-! QUICKSTART.md:139-152: 2 prefix tokens, 128 history slots, up to 16 candidates, padded to 256.
The engine takes the last 128 submitted events, skips those with a zero post or
author ID, then writes the rest from slot 0 (crates/common/xai-recsys/src/util.rs:2421-2428).
`events` marks the submitted events that have both IDs, oldest first. -/

def windowValid (H : Nat) (events : List Bool) : Nat :=
  ((events.drop (events.length - H)).filter id).length

-- `up` marks valid prefix tokens, n history events are stored, c candidates are sent.
def servedMask (up : Nat → Bool) (pre H n c i : Nat) : Bool :=
  if i < pre then up i else if i < pre + H then decide (i < pre + n) else decide (i < pre + H + c)

abbrev quickMask (up : Nat → Bool) (events : List Bool) (c : Nat) : Nat → Bool :=
  servedMask up 2 128 (windowValid 128 events) c

theorem quickstart_layout : paddedLen (2 + 128 + 16) = 256 ∧ (2 + 128) % 128 ≠ 0 := by decide

theorem window_le (H : Nat) (events : List Bool) : windowValid H events ≤ H := by
  have := List.length_filter_le id (events.drop (events.length - H))
  simp only [windowValid, List.length_drop] at *; omega

-- 1,000 valid events do not fill the window if two newer ones lack an ID.
theorem window_counts_recent :
    windowValid 128 (List.replicate 1000 true ++ [false, false]) = 126 := by decide +kernel

theorem quickstart_boundary (up : Nat → Bool) (events : List Bool) {c i j : Nat} (hc : c ≤ 16)
    (hi : 130 ≤ i ∧ i < 130 + c) (hj : 130 ≤ j ∧ j < 130 + c) (hne : j ≠ i) :
    (∃ b ∈ vis (inferRow (segmentIds (quickMask up events c) 130 false) 128 2 i), j ∈ b) ↔
      127 ≤ windowValid 128 events := by
  have vi : quickMask up events c i = true := by
    simp only [servedMask]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp; omega
  rw [infer_reads_candidate_iff (by decide) vi hi.1 (by omega) hj.1 hne]
  constructor
  · rintro ⟨t, ht, vt, e⟩
    simp only [servedMask] at vt
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at vt
    have := of_decide_eq_true vt; omega
  · intro h
    refine ⟨128, by decide, ?_, by omega⟩
    simp only [servedMask]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]; simp; omega

-- The training mask never exposes them, whatever the history.
theorem quickstart_train_isolated (up : Nat → Bool) (events : List Bool) {c i j : Nat} (hc : c ≤ 16)
    (hi : 130 ≤ i ∧ i < 130 + c) (hj : 130 ≤ j ∧ j < 130 + c) (hne : j ≠ i) :
    ¬ ∃ b ∈ vis (trainRow (segmentIds (quickMask up events c) 130 false) 128 2 i), j ∈ b := by
  have valid : ∀ k, 130 ≤ k ∧ k < 130 + c → quickMask up events c k = true := by
    intro k hk
    simp only [servedMask]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp; omega
  exact train_candidates_isolated (by decide) (segmentIds_wf _ _ _)
    (by simp [(candidate_iff _ 130 i false).mpr ⟨hi.1, valid i hi⟩]) (by omega) (by omega)
    ((candidate_iff _ 130 j false).mpr ⟨hj.1, valid j hj⟩) hne

-- With an aligned boundary the two kernels differ in one respect only: padded
-- history slots in visited blocks. With none, they read the same keys in the same order.
theorem kernels_agree {seg : Nat → Int} {B nb i : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hi : seg i ≠ 0) (hn : i / B < nb)
    (full : ∀ j, j / B < hub seg B nb → seg j = 1) :
    vis (trainRow seg B nb i) = vis (inferRow seg B nb i) := by
  rw [vis_train hB hw hi hn, vis_infer hB hw hi hn]
  congr 1
  apply List.map_congr_left; intro b hb
  apply List.filter_eq_self.mpr; intro j hj
  simp [full j ((mem_block hB).mp hj ▸ List.mem_range.mp hb)]

theorem infer_reads_padding {seg : Nat → Int} {B nb i j t : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (hi : seg i ≠ 0) (hn : i / B < nb) (hj : j / B < nb)
    (hp : seg j = 0) (ht : seg t = 1) (htn : t / B < nb) (le : j / B ≤ t / B) :
    (∃ b ∈ vis (inferRow seg B nb i), j ∈ b) ∧ ¬ ∃ b ∈ vis (trainRow seg B nb i), j ∈ b :=
  ⟨(infer_reads_iff hB hw hi hn).mpr
    (.inl (Nat.lt_of_le_of_lt le (history_below_hub hB ht htn))),
   train_ignores_padding hB hw hi hn hj hp⟩

theorem vis_fa3 (start B i : Nat) :
    vis (fa3Row start B i) =
      ((List.range ((start + B - 1) / B)).map (block B)) ++ if start ≤ i then [[i]] else [] := by
  simp only [vis, fa3Row, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro b _
    simp only [Function.comp, vis_block _ (fun _ => true)]
    exact List.filter_eq_self.mpr (by simp)
  · split <;> simp

theorem fa3_reads_iff {start B i j : Nat} (hB : 0 < B) :
    (∃ b ∈ vis (fa3Row start B i), j ∈ b) ↔
      j / B < (start + B - 1) / B ∨ (j = i ∧ start ≤ i) := by
  rw [vis_fa3]
  constructor
  · rintro ⟨b, hb, hjb⟩
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact .inl ((mem_block hB).mp hjb ▸ List.mem_range.mp hc)
    · split at h <;> simp at h
      subst h; simp at hjb; exact .inr ⟨hjb, by assumption⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨j/B, List.mem_range.mpr h, rfl⟩),
        (mem_block hB).mpr rfl⟩
    · exact ⟨[j], List.mem_append_right _ (by simp [h]), by simp⟩

-- Aligned, every candidate reads the whole history region, padding included, and itself.
theorem fa3_aligned {start B i j : Nat} (hB : 0 < B) (hd : B ∣ start) :
    (∃ b ∈ vis (fa3Row start B i), j ∈ b) ↔ j < start ∨ (j = i ∧ start ≤ i) := by
  rw [fa3_reads_iff hB]
  obtain ⟨q, rfl⟩ := hd
  have : (B * q + B - 1) / B = q := by
    rw [show B * q + B - 1 = B * q + (B - 1) by omega, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (by omega)]; rfl
  rw [this, Nat.div_lt_iff_lt_mul hB, Nat.mul_comm]

-- history_candidate_mask, the H100 training mask, with those bounds and length n.
def fa3Mask (start n q k : Nat) : Bool :=
  (decide (k < start) && decide (q < n)) || (decide (start ≤ q) && decide (q < n) && q == k)

-- It behaves as attend_padded_history=True whatever the config says.
theorem fa3_mask_attends_padding (v : Nat → Bool) (start n q k : Nat) (hq : q < n)
    (real : q < start ∨ v q = true) :
    fa3Mask start n q k = trainMask (segmentIds v start true) q k := by
  rw [Bool.eq_iff_iff]
  simp only [fa3Mask, trainMask, segmentIds]
  by_cases h1 : start ≤ q <;> by_cases h2 : start ≤ k <;> by_cases h3 : q = k <;>
    cases hv : v q <;> cases hk : v k <;> simp_all <;> omega

-- Unaligned, a candidate in the last history block also weighs its own key twice.
theorem fa3_self_twice {start B i : Nat} (hB : 0 < B) (hc : start ≤ i)
    (h : i / B < (start + B - 1) / B) : ∃ hist, vis (fa3Row start B i) = hist ++ [[i]] ∧
      ∃ b ∈ hist, i ∈ b :=
  ⟨_, by rw [vis_fa3]; simp only [hc, ite_true],
    block B (i/B), List.mem_map.mpr ⟨_, List.mem_range.mpr h, rfl⟩, (mem_block hB).mpr rfl⟩

-- Unaligned, candidates sharing the last history block are read by every query.
theorem fa3_leak {start B i j : Nat} (hB : 0 < B) (hj : j < (start + B - 1) / B * B) :
    ∃ b ∈ vis (fa3Row start B i), j ∈ b :=
  (fa3_reads_iff hB).mpr (.inl ((Nat.div_lt_iff_lt_mul hB).mpr hj))

-- At the quickstart boundary that is all 256 slots, however short the history.
theorem fa3_quickstart {i j : Nat} (hj : j < 256) : ∃ b ∈ vis (fa3Row 130 128 i), j ∈ b :=
  fa3_leak (by decide) hj

/-! ## Arithmetic interface

`sum` and `maxl` are reductions in an unspecified order. No field is assumed
associative, commutative or exact. `tame v` means finite. -/

structure Arith (α : Type) where
  zero : α
  one : α
  lowest : α      -- -inf, the kernel's initial running max
  sentinel : α    -- DEFAULT_MASK_VALUE
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  max : α → α → α
  neg : α → α
  exp : α → α
  rsqrt : α → α
  gelu : α → α
  cos : α → α
  sin : α → α
  isZero : α → Bool
  sum : List α → α
  maxl : List α → α
  tame : α → Prop

-- The one fact isolation needs. A masked weight is exp(sentinel - m) with m ≥ 1
-- or NaN, so its product with a finite value does not depend on that value.
def Arith.MaskAbsorbs (A : Arith α) : Prop := ∀ a x v w, A.tame v → A.tame w →
  A.mul (A.exp (A.sub A.sentinel (A.max a (A.max x A.one)))) v =
  A.mul (A.exp (A.sub A.sentinel (A.max a (A.max x A.one)))) w

-- Facts for dropping a masked entry altogether. They hold when no value is NaN
-- or infinite and reductions run left to right (up to the sign of zero).
structure Arith.Drops (A : Arith α) : Prop where
  weight : ∀ a x, A.exp (A.sub A.sentinel (A.max a (A.max x A.one))) = A.zero
  mul_zero : ∀ v, A.mul A.zero v = A.zero
  sum_zero : ∀ xs ys, A.sum (xs ++ A.zero :: ys) = A.sum (xs ++ ys)
  max_sentinel : ∀ xs ys, A.max (A.maxl (xs ++ A.sentinel :: ys)) A.one =
    A.max (A.maxl (xs ++ ys)) A.one

theorem Arith.Drops.absorbs {A : Arith α} (h : A.Drops) : A.MaskAbsorbs := by
  intro a x v w _ _; rw [h.weight, h.mul_zero, h.mul_zero]

/-! ## Attention over one row. ranker_attention_v2.py:97-179, :229-300 -/

structure Acc (α : Type) (H : Nat) where
  acc : Fin H → α
  m : α
  l : α

section forward
variable {α : Type} (A : Arith α)

def logits (score : Nat → α) (b : List (Nat × Bool)) : List α :=
  b.map fun e => if e.2 then score e.1 else A.sentinel

def step {H : Nat} (score : Nat → α) (val : Nat → Fin H → α) (s : Acc α H)
    (b : List (Nat × Bool)) : Acc α H :=
  let m := A.max s.m (A.max (A.maxl (logits A score b)) A.one)
  let w := fun e : Nat × Bool => A.exp (A.sub (if e.2 then score e.1 else A.sentinel) m)
  let scale := A.exp (A.sub s.m m)
  { acc := fun h => A.add (A.mul (s.acc h) scale) (A.sum (b.map fun e => A.mul (w e) (val e.1 h)))
    m := m
    l := A.add (A.mul s.l scale) (A.sum (b.map w)) }

def attendFrom {H : Nat} (score : Nat → α) (val : Nat → Fin H → α) (s : Acc α H) (r : Row) :
    Acc α H := r.foldl (step A score val) s

def attend {H : Nat} (score : Nat → α) (val : Nat → Fin H → α) (r : Row) : Fin H → α :=
  let s := attendFrom A score val ⟨fun _ => A.zero, A.lowest, A.zero⟩ r
  fun h => A.div (s.acc h) (if A.isZero s.l then A.one else s.l)

/-! ## Transformer. transformer.py:449-625, 689-990; layers.py:45-70, 109-360, 728-790 -/

structure Dims where
  D : Nat   -- model width
  K : Nat   -- key/value heads
  G : Nat   -- query heads per key/value head
  M : Nat   -- half the head width
  F : Nat   -- feed-forward width

abbrev Dims.H (d : Dims) := d.M + d.M

def Dims.qkv (d : Dims) := d.K * ((d.G + 2) * d.H)

-- Column of the merged projection holding head slot g of kv-head k.
def Dims.col (d : Dims) (k : Fin d.K) (g : Fin (d.G + 2)) (h : Fin d.H) : Fin d.qkv :=
  ⟨k * ((d.G + 2) * d.H) + (g * d.H + h), by
    have a : g * d.H + h < (d.G + 2) * d.H := by
      calc g * d.H + h < g * d.H + d.H := by omega
        _ = (g + 1) * d.H := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ g.2
    calc _ < k * ((d.G + 2) * d.H) + (d.G + 2) * d.H := by omega
      _ = (k + 1) * ((d.G + 2) * d.H) := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ k.2⟩

theorem divmod_unique {n a b r s : Nat} (hr : r < n) (hs : s < n) (h : a * n + r = b * n + s) :
    a = b ∧ r = s := by
  have hn : 0 < n := by omega
  have := congrArg (· / n) h
  simp only [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs] at this
  simp only [Nat.add_zero] at this
  subst this; exact ⟨rfl, by omega⟩

-- No two (head, slot, component) triples share a weight column.
theorem col_injective (d : Dims) {k k' : Fin d.K} {g g' : Fin (d.G + 2)} {h h' : Fin d.H}
    (e : d.col k g h = d.col k' g' h') : k = k' ∧ g = g' ∧ h = h' := by
  have e := congrArg Fin.val e
  simp only [Dims.col] at e
  have bound : ∀ (g : Fin (d.G + 2)) (h : Fin d.H), g * d.H + h < (d.G + 2) * d.H := fun g h => by
    calc g * d.H + h < g * d.H + d.H := by omega
      _ = (g + 1) * d.H := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ g.2
  obtain ⟨a, b⟩ := divmod_unique (bound g h) (bound g' h') e
  obtain ⟨b, c⟩ := divmod_unique h.2 h'.2 b
  exact ⟨Fin.ext a, Fin.ext b, Fin.ext c⟩

-- Choices shared by every layer.
structure Config (α : Type) (d : Dims) where
  eps : α
  width : Nat → α                -- element count as a number, for means
  scale : α                      -- sm_scale
  cap : α → α                    -- identity, tanh cap or soft-sign cap
  qkNorm : Bool
  angle : Nat → Fin d.M → α      -- RoPE angle at a position

structure Layer (α : Type) (d : Dims) where
  preAttn : Fin d.D → α
  qkv : Fin d.D → Fin d.qkv → α
  qGain : Fin d.K → Fin d.G → Fin d.H → α
  kGain : Fin d.K → Fin d.H → α
  out : Fin d.K → Fin d.G → Fin d.H → Fin d.D → α
  postAttn : Option (Fin d.D → α)   -- primer_norm
  preFfn : Fin d.D → α
  up : Fin d.D → Fin d.F → α
  down : Fin d.F → Fin d.D → α
  postFfn : Option (Fin d.D → α)
  tail : Bool                       -- candidate-only layer

variable {A} {d : Dims}

def sumOver (A : Arith α) (n : Nat) (f : Fin n → α) : α := A.sum ((List.finRange n).map f)

def rms (A : Arith α) (C : Config α d) (xs : List α) : α :=
  A.rsqrt (A.add (A.div (A.sum (xs.map fun x => A.mul x x)) (C.width xs.length)) C.eps)

def norm (A : Arith α) (C : Config α d) {n : Nat} (gain x : Fin n → α) : Fin n → α := fun i =>
  A.mul (A.mul (x i) (rms A C ((List.finRange n).map x))) (gain i)

def rope (A : Arith α) (C : Config α d) (pos : Nat) (x : Fin d.H → α) : Fin d.H → α := fun h =>
  if lt : h.1 < d.M then
    A.add (A.mul (x h) (A.cos (C.angle pos ⟨h, lt⟩)))
      (A.mul (A.neg (x ⟨h + d.M, Nat.add_lt_add_right lt _⟩)) (A.sin (C.angle pos ⟨h, lt⟩)))
  else
    A.add (A.mul (x h) (A.cos (C.angle pos ⟨h - d.M, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt lt) h.2⟩)))
      (A.mul (x ⟨h - d.M, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩) (A.sin (C.angle pos ⟨h - d.M, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt lt) h.2⟩)))

-- Slot g of the merged projection for a normalized token.
def proj (A : Arith α) (C : Config α d) (L : Layer α d) (x : Fin d.D → α)
    (k : Fin d.K) (g : Fin (d.G + 2)) (h : Fin d.H) : α :=
  sumOver A d.D fun c => A.mul (norm A C L.preAttn x c) (L.qkv c (d.col k g h))

def query (A : Arith α) (C : Config α d) (L : Layer α d) (pos : Nat) (x : Fin d.D → α)
    (k : Fin d.K) (g : Fin d.G) : Fin d.H → α :=
  let q := fun k (g : Fin d.G) => proj A C L x k ⟨g, by omega⟩
  let s := rms A C ((List.finRange d.K).flatMap fun k => (List.finRange d.G).flatMap fun g =>
    (List.finRange d.H).map (q k g))
  rope A C pos fun h => if C.qkNorm then A.mul (A.mul (q k g h) s) (L.qGain k g h) else q k g h

def key (A : Arith α) (C : Config α d) (L : Layer α d) (pos : Nat) (x : Fin d.D → α)
    (k : Fin d.K) : Fin d.H → α :=
  let q := fun k => proj A C L x k ⟨d.G, by omega⟩
  let s := rms A C ((List.finRange d.K).flatMap fun k => (List.finRange d.H).map (q k))
  rope A C pos fun h => if C.qkNorm then A.mul (A.mul (q k h) s) (L.kGain k h) else q k h

def value (A : Arith α) (C : Config α d) (L : Layer α d) (x : Fin d.D → α) (k : Fin d.K) :
    Fin d.H → α := proj A C L x k ⟨d.G + 1, by omega⟩

def optNorm (A : Arith α) (C : Config α d) (g : Option (Fin d.D → α)) (x : Fin d.D → α) :
    Fin d.D → α := match g with | none => x | some g => norm A C g x

def attention (A : Arith α) (C : Config α d) (L : Layer α d) (row : Row) (pos : Nat → Nat)
    (h : Nat → Fin d.D → α) (i : Nat) : Fin d.D → α :=
  let head := fun (k : Fin d.K) (g : Fin d.G) =>
    let q := query A C L (pos i) (h i) k g
    attend A
      (fun j => C.cap (A.mul (sumOver A d.H fun c => A.mul (q c) (key A C L (pos j) (h j) k c)) C.scale))
      (fun j => value A C L (h j) k) row
  fun c => A.sum ((List.finRange d.K).flatMap fun k => (List.finRange d.G).flatMap fun g =>
    (List.finRange d.H).map fun x => A.mul (head k g x) (L.out k g x c))

def ffn (A : Arith α) (C : Config α d) (L : Layer α d) (x : Fin d.D → α) : Fin d.D → α :=
  let u := fun f => A.gelu (sumOver A d.D fun c => A.mul (norm A C L.preFfn x c) (L.up c f))
  fun c => sumOver A d.F fun f => A.mul (u f) (L.down f c)

-- One decoder layer. `upd i` says whether a candidate-only layer writes token i.
def layer (A : Arith α) (C : Config α d) (L : Layer α d) (rows : Nat → Row) (pos : Nat → Nat)
    (upd : Nat → Bool) (h : Nat → Fin d.D → α) : Nat → Fin d.D → α := fun i =>
  if L.tail && !upd i then h i else
  let r := fun c => A.add (h i c) (optNorm A C L.postAttn (attention A C L (rows i) pos h i) c)
  fun c => A.add (r c) (optNorm A C L.postFfn (ffn A C L r) c)

def run (A : Arith α) (C : Config α d) (rows : Nat → Row) (pos : Nat → Nat) (upd : Nat → Bool)
    (Ls : List (Layer α d)) (h : Nat → Fin d.D → α) : Nat → Fin d.D → α :=
  Ls.foldl (fun h L => layer A C L rows pos upd h) h

-- Every value vector the network forms is finite.
def Tame (A : Arith α) (C : Config α d) (rows : Nat → Row) (pos : Nat → Nat) (upd : Nat → Bool) :
    List (Layer α d) → (Nat → Fin d.D → α) → Prop
  | [], _ => True
  | L :: Ls, h => (∀ j k c, A.tame (value A C L (h j) k c)) ∧
      Tame A C rows pos upd Ls (layer A C L rows pos upd h)

/-! ## Simulation: matching rows give matching states at every depth -/

inductive Zip (R : β → γ → Prop) : List β → List γ → Prop
  | nil : Zip R [] []
  | cons : R a b → Zip R as bs → Zip R (a :: as) (b :: bs)

theorem Zip.map_eq {R : β → γ → Prop} {f : β → δ} {g : γ → δ} (h : ∀ a b, R a b → f a = g b) :
    Zip R as bs → as.map f = bs.map g
  | .nil => rfl
  | .cons r t => by rw [List.map_cons, List.map_cons, h _ _ r, Zip.map_eq h t]

theorem Zip.refl_mem {R : β → β → Prop} : (as : List β) → (∀ a ∈ as, R a a) → Zip R as as
  | [], _ => .nil
  | a :: as, h => .cons (h a (by simp)) (Zip.refl_mem as fun b hb => h b (by simp [hb]))

theorem Zip.append {R : β → γ → Prop} : Zip R as bs → Zip R cs ds → Zip R (as ++ cs) (bs ++ ds)
  | .nil, h => h
  | .cons r t, h => .cons r (Zip.append t h)

theorem Zip.map {R : β' → γ' → Prop} {f : β → β'} {g : γ → γ'} {S : β → γ → Prop}
    (h : ∀ a b, S a b → R (f a) (g b)) : Zip S as bs → Zip R (as.map f) (bs.map g)
  | .nil => .nil
  | .cons r t => .cons (h _ _ r) (Zip.map h t)

-- Same mask bit, and related keys wherever the bit is set.
def Entry (R : Nat → Nat → Prop) (e e' : Nat × Bool) : Prop :=
  e.2 = e'.2 ∧ (e.2 = true → R e.1 e'.1)

abbrev RowSim (R : Nat → Nat → Prop) : Row → Row → Prop := Zip (Zip (Entry R))

theorem step_sim (hA : A.MaskAbsorbs) {R : Nat → Nat → Prop} {H : Nat} {sc sc' : Nat → α}
    {v v' : Nat → Fin H → α} (hs : ∀ j j', R j j' → sc j = sc' j')
    (hv : ∀ j j', R j j' → v j = v' j') (tv : ∀ j h, A.tame (v j h))
    (tv' : ∀ j h, A.tame (v' j h)) (s : Acc α H) {b b' : List (Nat × Bool)}
    (hb : Zip (Entry R) b b') : step A sc v s b = step A sc' v' s b' := by
  have e1 : ∀ e e', Entry R e e' →
      (if e.2 then sc e.1 else A.sentinel) = (if e'.2 then sc' e'.1 else A.sentinel) := by
    rintro ⟨j, x⟩ ⟨j', x'⟩ ⟨rfl, h⟩
    cases x
    · rfl
    · simp only [ite_true]; exact hs _ _ (h rfl)
  have hl : logits A sc b = logits A sc' b' := Zip.map_eq e1 hb
  simp only [step, hl, Acc.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext h
    congr 2
    apply Zip.map_eq _ hb
    intro e e' he
    rw [e1 e e' he]
    obtain ⟨j, x⟩ := e; obtain ⟨j', x'⟩ := e'
    obtain ⟨hx, hr⟩ := he
    simp only at hx hr ⊢; subst hx
    cases x
    · simpa using hA _ _ _ _ (tv j h) (tv' j' h)
    · rw [hv _ _ (hr rfl)]
  · congr 2
    exact Zip.map_eq (fun e e' he => by rw [e1 e e' he]) hb

theorem attend_sim (hA : A.MaskAbsorbs) {R : Nat → Nat → Prop} {H : Nat} {sc sc' : Nat → α}
    {v v' : Nat → Fin H → α} (hs : ∀ j j', R j j' → sc j = sc' j')
    (hv : ∀ j j', R j j' → v j = v' j') (tv : ∀ j h, A.tame (v j h))
    (tv' : ∀ j h, A.tame (v' j h)) {r r' : Row} (hr : RowSim R r r') :
    attend A sc v r = attend A sc' v' r' := by
  have : ∀ s, attendFrom A sc v s r = attendFrom A sc' v' s r' := by
    induction hr with
    | nil => intro s; rfl
    | cons hb _ ih =>
      intro s
      simp only [attendFrom, List.foldl_cons] at ih ⊢
      rw [step_sim hA hs hv tv tv' s hb]; exact ih _
  simp only [attend, this]

-- One induction carries every invariance below through all layers.
theorem run_sim (hA : A.MaskAbsorbs) (C : Config α d) {R : Nat → Nat → Prop}
    {rows rows' : Nat → Row} {pos pos' : Nat → Nat} {upd upd' : Nat → Bool}
    (hrow : ∀ i i', R i i' → RowSim R (rows i) (rows' i'))
    (hpos : ∀ i i', R i i' → pos i = pos' i') (hupd : ∀ i i', R i i' → upd i = upd' i')
    (Ls : List (Layer α d)) : ∀ {h h' : Nat → Fin d.D → α},
    Tame A C rows pos upd Ls h → Tame A C rows' pos' upd' Ls h' →
    (∀ i i', R i i' → h i = h' i') →
    ∀ i i', R i i' → run A C rows pos upd Ls h i = run A C rows' pos' upd' Ls h' i' := by
  induction Ls with
  | nil => intro h h' _ _ hh; exact hh
  | cons L Ls ih =>
    intro h h' t t' hh
    refine ih t.2 t'.2 fun i i' hi => ?_
    have ha : attention A C L (rows i) pos h i = attention A C L (rows' i') pos' h' i' := by
      have : ∀ (k : Fin d.K) (g : Fin d.G), attend A
          (fun j => C.cap (A.mul (sumOver A d.H fun c =>
            A.mul (query A C L (pos i) (h i) k g c) (key A C L (pos j) (h j) k c)) C.scale))
          (fun j => value A C L (h j) k) (rows i) = attend A
          (fun j => C.cap (A.mul (sumOver A d.H fun c =>
            A.mul (query A C L (pos' i') (h' i') k g c) (key A C L (pos' j) (h' j) k c)) C.scale))
          (fun j => value A C L (h' j) k) (rows' i') := by
        intro k g
        apply attend_sim hA _ _ (fun j c => t.1 j k c) (fun j c => t'.1 j k c) (hrow i i' hi)
        · intro j j' hj; simp only [hh i i' hi, hpos i i' hi, hh j j' hj, hpos j j' hj]
        · intro j j' hj; simp only [hh j j' hj]
      simp only [attention, this]
    simp only [layer, ha, hh i i' hi, hupd i i' hi]

-- Under `Drops`, masked entries can be deleted from the rows.
def clean (r : Row) : Row := r.map fun b => b.filter (·.2)

theorem sum_clean (h : A.Drops) (f : Nat × Bool → α) (hf : ∀ e, e.2 = false → f e = A.zero) :
    ∀ (b : List (Nat × Bool)) (pre : List α),
      A.sum (pre ++ b.map f) = A.sum (pre ++ (b.filter (·.2)).map f)
  | [], _ => rfl
  | e :: b, pre => by
    cases he : e.2
    · rw [List.map_cons, hf e he, h.sum_zero, List.filter_cons_of_neg (by simp [he])]
      exact sum_clean h f hf b pre
    · rw [List.filter_cons_of_pos (by simp [he]), List.map_cons, List.map_cons]
      have := sum_clean h f hf b (pre ++ [f e])
      simpa using this

theorem max_clean (h : A.Drops) (sc : Nat → α) : ∀ (b : List (Nat × Bool)) (pre : List α),
    A.max (A.maxl (pre ++ logits A sc b)) A.one =
      A.max (A.maxl (pre ++ logits A sc (b.filter (·.2)))) A.one
  | [], _ => rfl
  | e :: b, pre => by
    cases he : e.2
    · rw [List.filter_cons_of_neg (by simp [he]), logits, List.map_cons]
      simp only [he, Bool.false_eq_true, ite_false]
      rw [h.max_sentinel]; exact max_clean h sc b pre
    · rw [List.filter_cons_of_pos (by simp [he]), logits, logits, List.map_cons, List.map_cons]
      have := max_clean h sc b (pre ++ [if e.2 then sc e.1 else A.sentinel])
      simpa [logits] using this

theorem step_clean (h : A.Drops) {H : Nat} (sc : Nat → α) (v : Nat → Fin H → α) (s : Acc α H)
    (b : List (Nat × Bool)) : step A sc v s b = step A sc v s (b.filter (·.2)) := by
  have hm := max_clean h sc b []
  simp only [List.nil_append] at hm
  simp only [step, hm, Acc.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext x
    congr 1
    exact sum_clean h _ (fun e he => by simp [he, h.weight, h.mul_zero]) b []
  · congr 1
    exact sum_clean h _ (fun e he => by simp [he, h.weight]) b []

theorem attend_clean (h : A.Drops) {H : Nat} (sc : Nat → α) (v : Nat → Fin H → α) (r : Row) :
    attend A sc v r = attend A sc v (clean r) := by
  have : ∀ s, attendFrom A sc v s r = attendFrom A sc v s (clean r) := by
    induction r with
    | nil => intro s; rfl
    | cons b r ih =>
      intro s
      simp only [attendFrom, clean, List.map_cons, List.foldl_cons] at ih ⊢
      rw [← step_clean h]; exact ih _
  simp only [attend, this]

theorem run_clean (h : A.Drops) (C : Config α d) (rows : Nat → Row) (pos : Nat → Nat)
    (upd : Nat → Bool) (Ls : List (Layer α d)) (x : Nat → Fin d.D → α) :
    run A C rows pos upd Ls x = run A C (fun i => clean (rows i)) pos upd Ls x := by
  have : ∀ L y, layer A C L rows pos upd y = layer A C L (fun i => clean (rows i)) pos upd y := by
    intro L y; funext i; simp only [layer, attention, ← attend_clean h]
  simp only [run, this]

theorem clean_eq_vis (r : Row) : clean r = (vis r).map fun b => b.map fun j => (j, true) := by
  simp only [clean, vis, List.map_map]
  apply List.map_congr_left; intro b _
  simp only [Function.comp, List.map_map]
  symm
  conv => rhs; rw [← List.map_id (b.filter (·.2))]
  apply List.map_congr_left
  rintro ⟨j, x⟩ he
  have := (List.mem_filter.mp he).2
  simp at this; simp [this]

/-! ## What the network guarantees -/

theorem upper_congr {seg seg' : Nat → Int} {B nb i i' : Nat} (hh : hub seg B nb = hub seg' B nb)
    (h1 : blockHas seg B (i/B) 1 = blockHas seg' B (i'/B) 1)
    (h2 : blockHas seg B (i/B) (-1) = blockHas seg' B (i'/B) (-1)) :
    upper seg B nb i = upper seg' B nb i' := by simp only [upper, hh, h1, h2]

-- Two requests for the training kernel. They share valid history and token i.
-- Everything else may differ: other candidates (count, content, validity) and
-- whatever sits in padded slots.
def SameFor (seg : Nat → Int) (i j j' : Nat) : Prop := j = j' ∧ (seg j = 1 ∨ j = i)

theorem trainRow_sim {seg seg' : Nat → Int} {B nb i q : Nat} (hB : 0 < B) (hw : WellFormed seg)
    (hw' : WellFormed seg') (hh : ∀ j, seg j = 1 ↔ seg' j = 1) (hi : seg i = seg' i)
    (h0 : seg i ≠ 0) (hn : ∀ j, seg j = 1 ∨ j = i → j / B < nb) (hq : seg q = 1 ∨ q = i) :
    RowSim (SameFor seg i) (trainRow seg B nb q) (trainRow seg' B nb q) := by
  have q0 : seg q ≠ 0 ∧ seg q = seg' q := by
    rcases hq with h | rfl
    · exact ⟨by simp [h], by rw [h, (hh q).mp h]⟩
    · exact ⟨h0, hi⟩
  have uh := hub_congr hB hh nb
  have hv : visited seg B nb q = visited seg' B nb q := by
    unfold visited
    rw [upper_valid hB hw q0.1, upper_valid hB hw' (q0.2 ▸ q0.1), ← uh]
    congr 1
    by_cases hle : hub seg B nb ≤ q / B
    · have hc : seg q = -1 := by
        rcases hw q with e | e | e
        · exact absurd (history_below_hub hB e (hn q hq)) (by omega)
        · exact absurd e q0.1
        · exact e
      rw [(blockHas_iff hB).mpr ⟨q, rfl, hc⟩, (blockHas_iff hB).mpr ⟨q, rfl, q0.2 ▸ hc⟩]
    · simp [hle]
  unfold trainRow
  rw [← hv]
  refine Zip.map (S := (· = ·)) ?_ (Zip.refl_mem _ fun _ _ => rfl)
  rintro b _ rfl
  refine Zip.map (S := (· = ·)) ?_ (Zip.refl_mem _ fun _ _ => rfl)
  rintro j _ rfl
  have hb : (seg j == 1) = (seg' j == 1) := by rw [Bool.eq_iff_iff]; simpa using hh j
  refine ⟨by simp only [trainMask, ← q0.2, hb], fun hm => ⟨rfl, ?_⟩⟩
  simp only [trainMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm.2 with h | rfl
  · exact .inl h
  · exact hq

variable (C : Config α d)

-- Candidate isolation for the training kernel, any depth, width, parameters,
-- block size and boundary. The candidate-only tail is covered by `upd`.
theorem train_isolation (hA : A.MaskAbsorbs) {seg seg' : Nat → Int} {B nb i : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (hw' : WellFormed seg') (hh : ∀ j, seg j = 1 ↔ seg' j = 1)
    (hi : seg i = seg' i) (h0 : seg i ≠ 0) (hn : ∀ j, seg j = 1 ∨ j = i → j / B < nb)
    {pos pos' : Nat → Nat} {upd upd' : Nat → Bool} (Ls : List (Layer α d))
    {h h' : Nat → Fin d.D → α}
    (same : ∀ j, seg j = 1 ∨ j = i → h j = h' j ∧ pos j = pos' j ∧ upd j = upd' j)
    (t : Tame A C (trainRow seg B nb) pos upd Ls h)
    (t' : Tame A C (trainRow seg' B nb) pos' upd' Ls h') :
    run A C (trainRow seg B nb) pos upd Ls h i = run A C (trainRow seg' B nb) pos' upd' Ls h' i := by
  refine run_sim hA C (R := SameFor seg i) ?_ ?_ ?_ Ls t t' ?_ i i ⟨rfl, .inr rfl⟩
  · rintro q _ ⟨rfl, hq⟩; exact trainRow_sim hB hw hw' hh hi h0 hn hq
  all_goals rintro q _ ⟨rfl, hq⟩
  · exact (same q hq).2.1
  · exact (same q hq).2.2
  · exact (same q hq).1

-- The inference kernel gives the same guarantee only up to the last history
-- block. Both requests must agree on every slot in those blocks, padding included.
theorem infer_isolation (hA : A.MaskAbsorbs) {seg seg' : Nat → Int} {B nb i : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (hw' : WellFormed seg') (hh : ∀ j, seg j = 1 ↔ seg' j = 1)
    (hi : seg i = seg' i) (h0 : seg i ≠ 0) (hn : i / B < nb)
    {pos pos' : Nat → Nat} {upd upd' : Nat → Bool} (Ls : List (Layer α d))
    {h h' : Nat → Fin d.D → α}
    (same : ∀ j, j / B < hub seg B nb ∨ j = i →
      seg j = seg' j ∧ h j = h' j ∧ pos j = pos' j ∧ upd j = upd' j)
    (t : Tame A C (inferRow seg B nb) pos upd Ls h)
    (t' : Tame A C (inferRow seg' B nb) pos' upd' Ls h') :
    run A C (inferRow seg B nb) pos upd Ls h i = run A C (inferRow seg' B nb) pos' upd' Ls h' i := by
  have uh := hub_congr hB hh nb
  refine run_sim hA C (R := fun j j' => j = j' ∧ (j / B < hub seg B nb ∨ j = i)) ?_ ?_ ?_ Ls t t'
    ?_ i i ⟨rfl, .inr rfl⟩
  · rintro q _ ⟨rfl, hq⟩
    have hu : upper seg B nb q = upper seg' B nb q := by
      by_cases hz : seg q = 0
      · have hlt : q / B < hub seg B nb := hq.resolve_right fun e => h0 (e ▸ hz)
        have c : ∀ s, blockHas seg B (q/B) s = blockHas seg' B (q/B) s := fun s =>
          blockHas_congr hB fun j hj => by rw [(same j (.inl (hj ▸ hlt))).1]
        exact upper_congr uh (c _) (c _)
      · rw [upper_valid hB hw hz, upper_valid hB hw' ((same q hq).1 ▸ hz), uh]
    have ht : (decide (upper seg B nb q ≤ q/B) && blockHas seg B (q/B) (-1)) =
        (decide (upper seg' B nb q ≤ q/B) && blockHas seg' B (q/B) (-1)) := by
      rw [← hu]
      by_cases hlt : q / B < hub seg B nb
      · rw [blockHas_congr hB fun j hj => by rw [(same j (.inl (hj ▸ hlt))).1]]
      · have e : q = i := hq.resolve_left hlt
        subst e
        have hc : seg q = -1 := by
          rcases hw q with e | e | e
          · exact absurd (history_below_hub hB e hn) hlt
          · exact absurd e h0
          · exact e
        rw [(blockHas_iff hB).mpr ⟨q, rfl, hc⟩, (blockHas_iff hB).mpr ⟨q, rfl, hi ▸ hc⟩]
    unfold inferRow
    rw [← ht, ← hu, ← (same q hq).1]
    apply Zip.append
    · refine Zip.map (S := fun b b' => b = b' ∧ b < hub seg B nb) ?_ (Zip.refl_mem _ ?_)
      · rintro b _ ⟨rfl, hb⟩
        refine Zip.map (S := fun j j' => j = j' ∧ j / B = b) ?_ (Zip.refl_mem _ ?_)
        · rintro j _ ⟨rfl, hj⟩; exact ⟨rfl, fun _ => ⟨rfl, .inl (hj ▸ hb)⟩⟩
        · intro j hj; exact ⟨rfl, (mem_block hB).mp hj⟩
      · intro b hb
        refine ⟨rfl, Nat.lt_of_lt_of_le (List.mem_range.mp hb) ?_⟩
        unfold upper; split <;> omega
    · split
      · exact .cons (.cons ⟨rfl, fun _ => ⟨rfl, hq⟩⟩ .nil) .nil
      · exact .nil
  all_goals rintro q _ ⟨rfl, hq⟩
  · exact (same q hq).2.2.1
  · exact (same q hq).2.2.2
  · exact (same q hq).2.1

-- With an aligned boundary, agreeing on the history region is enough.
theorem infer_isolation_aligned (hA : A.MaskAbsorbs) {seg seg' : Nat → Int} {B nb i start : Nat}
    (hB : 0 < B) (hd : B ∣ start) (hs : ∀ j, seg j = 1 → j < start)
    (hw : WellFormed seg) (hw' : WellFormed seg') (hh : ∀ j, seg j = 1 ↔ seg' j = 1)
    (hi : seg i = seg' i) (h0 : seg i ≠ 0) (hn : i / B < nb)
    {pos pos' : Nat → Nat} {upd upd' : Nat → Bool} (Ls : List (Layer α d))
    {h h' : Nat → Fin d.D → α}
    (same : ∀ j, j < start ∨ j = i → seg j = seg' j ∧ h j = h' j ∧ pos j = pos' j ∧ upd j = upd' j)
    (t : Tame A C (inferRow seg B nb) pos upd Ls h)
    (t' : Tame A C (inferRow seg' B nb) pos' upd' Ls h') :
    run A C (inferRow seg B nb) pos upd Ls h i = run A C (inferRow seg' B nb) pos' upd' Ls h' i :=
  infer_isolation C hA hB hw hw' hh hi h0 hn Ls
    (fun j hj => same j (hj.imp (fun hj => by
      have := (Nat.div_lt_iff_lt_mul hB).mp hj
      exact Nat.lt_of_lt_of_le this (hub_aligned hB hd hs)) id)) t t'

-- H100 key schedule under the same recurrence. Same guarantee when aligned;
-- padded history is always an input.
theorem fa3_isolation (hA : A.MaskAbsorbs) {start B i : Nat} (hB : 0 < B) (hd : B ∣ start)
    {pos pos' : Nat → Nat} {upd upd' : Nat → Bool} (Ls : List (Layer α d))
    {h h' : Nat → Fin d.D → α}
    (same : ∀ j, j < start ∨ j = i → h j = h' j ∧ pos j = pos' j ∧ upd j = upd' j)
    (t : Tame A C (fa3Row start B) pos upd Ls h) (t' : Tame A C (fa3Row start B) pos' upd' Ls h') :
    run A C (fa3Row start B) pos upd Ls h i = run A C (fa3Row start B) pos' upd' Ls h' i := by
  refine run_sim hA C (R := fun j j' => j = j' ∧ (j < start ∨ j = i)) ?_ ?_ ?_ Ls t t' ?_ i i
    ⟨rfl, .inr rfl⟩
  · rintro q _ ⟨rfl, hq⟩
    refine Zip.refl_mem _ fun b hb => Zip.refl_mem _ fun e he => ⟨rfl, fun hx => ⟨rfl, ?_⟩⟩
    have : ∃ b ∈ vis (fa3Row start B q), e.1 ∈ b :=
      ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hx⟩, rfl⟩⟩
    rcases (fa3_aligned hB hd).mp this with h | ⟨h, _⟩
    · exact .inl h
    · rw [h]; exact hq
  all_goals rintro q _ ⟨rfl, hq⟩
  · exact (same q hq).2.1
  · exact (same q hq).2.2
  · exact (same q hq).1

/-! Packed training rows. ranker_attention_varlen.py:200-345, block_q = block_kv.
A user occupying slots [o, o+n) is attended with offsets relative to o, and
slots past n read as padding. -/

def packedSeg (seg : Nat → Int) (o n r : Nat) : Int := if r < n then seg (o + r) else 0

def packedRow (seg : Nat → Int) (o n B nb r : Nat) : Row :=
  (trainRow (packedSeg seg o n) B nb r).map fun b => b.map fun e => (o + e.1, e.2)

-- A user's output is what the unpacked sequence would give. Neighbours in the
-- pack, and the user's place in it, have no effect.
theorem packed_eq_standalone (hA : A.MaskAbsorbs) {seg seg' : Nat → Int} {o n B nb : Nat}
    (hs : ∀ r, seg' r = packedSeg seg o n r) {rows : Nat → Row}
    (hr : ∀ r, r < n → rows (o + r) = packedRow seg o n B nb r)
    {pos pos' : Nat → Nat} {upd upd' : Nat → Bool} (Ls : List (Layer α d))
    {h h' : Nat → Fin d.D → α}
    (same : ∀ r, r < n → h (o + r) = h' r ∧ pos (o + r) = pos' r ∧ upd (o + r) = upd' r)
    (t : Tame A C rows pos upd Ls h) (t' : Tame A C (trainRow seg' B nb) pos' upd' Ls h')
    (r : Nat) (hrn : r < n) :
    run A C rows pos upd Ls h (o + r) = run A C (trainRow seg' B nb) pos' upd' Ls h' r := by
  refine run_sim hA C (R := fun j j' => j = o + j' ∧ j' < n) ?_ ?_ ?_ Ls t t' ?_ _ _ ⟨rfl, hrn⟩
  · rintro _ q ⟨rfl, hq⟩
    rw [hr q hq, packedRow, show packedSeg seg o n = seg' from (funext hs).symm]
    conv => rhs; rw [← List.map_id (trainRow seg' B nb q)]
    refine Zip.map (S := fun b b' => b = b' ∧ b ∈ trainRow seg' B nb q) ?_
      (Zip.refl_mem _ fun _ h => ⟨rfl, h⟩)
    rintro b _ ⟨rfl, hb⟩
    conv => rhs; rw [id, ← List.map_id b]
    refine Zip.map (S := fun e e' => e = e' ∧ e ∈ b) ?_ (Zip.refl_mem _ fun _ h => ⟨rfl, h⟩)
    rintro e _ ⟨rfl, he⟩
    refine ⟨rfl, fun hx => ⟨rfl, ?_⟩⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    simp only [trainMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx.2 with h1 | rfl
    · rw [hs, packedSeg] at h1
      by_cases hj : j < n
      · exact hj
      · simp [hj] at h1
    · exact hq
  all_goals rintro _ q ⟨rfl, hq⟩
  · exact (same q hq).2.1
  · exact (same q hq).2.2
  · exact (same q hq).1

-- Slot invariance. A candidate moved to another slot past the history keeps its
-- output, so ordering is a function of (user, history, candidate).
theorem slot_invariance (hD : A.Drops) {seg seg' : Nat → Int} {B nb i i' : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (hw' : WellFormed seg') (hh : ∀ j, seg j = 1 ↔ seg' j = 1)
    (hn : ∀ j, seg j = 1 → j / B < nb) (hin : i / B < nb) (hin' : i' / B < nb)
    (hi : seg i = -1) (hi' : seg' i' = -1)
    (past : hub seg B nb ≤ i / B) (past' : hub seg B nb ≤ i' / B)
    {pos pos' : Nat → Nat} {upd upd' : Nat → Bool} (Ls : List (Layer α d))
    {h h' : Nat → Fin d.D → α}
    (same : ∀ j, seg j = 1 → h j = h' j ∧ pos j = pos' j ∧ upd j = upd' j)
    (cand : h i = h' i' ∧ pos i = pos' i' ∧ upd i = upd' i')
    (t : Tame A C (fun i => clean (trainRow seg B nb i)) pos upd Ls h)
    (t' : Tame A C (fun i => clean (trainRow seg' B nb i)) pos' upd' Ls h') :
    run A C (trainRow seg B nb) pos upd Ls h i = run A C (trainRow seg' B nb) pos' upd' Ls h' i' := by
  rw [run_clean hD C (trainRow seg B nb), run_clean hD C (trainRow seg' B nb)]
  have uh := hub_congr hB hh nb
  have low : ∀ q, hub seg B nb ≤ q / B → ∀ b ∈ List.range (hub seg B nb),
      ((block B b).filter fun j => seg j == 1 || q == j) = (block B b).filter fun j => seg j == 1 := by
    intro q hq b hb
    apply List.filter_congr; intro j hj
    have hj := (mem_block hB).mp hj
    have hb := List.mem_range.mp hb
    have : q ≠ j := by rintro rfl; omega
    simp [this]
  have low' : ∀ q, hub seg B nb ≤ q / B → ∀ b ∈ List.range (hub seg B nb),
      ((block B b).filter fun j => seg' j == 1 || q == j) =
        (block B b).filter fun j => seg j == 1 := by
    intro q hq b hb
    rw [← low q hq b hb]
    apply List.filter_congr; intro j _
    congr 1; rw [Bool.eq_iff_iff]; simpa using (hh j).symm
  have same' : ∀ q, seg q = 1 → ∀ b, ((block B b).filter fun j => seg' j == 1 || q == j) =
      (block B b).filter fun j => seg j == 1 := by
    intro q hq b
    apply List.filter_congr; intro j _
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq]
    rw [← hh j]
    exact ⟨fun h => h.elim id (fun e => e ▸ hq), .inl⟩
  have same1 : ∀ q, seg q = 1 → ∀ b, ((block B b).filter fun j => seg j == 1 || q == j) =
      (block B b).filter fun j => seg j == 1 := by
    intro q hq b
    apply List.filter_congr; intro j _
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h => h.elim id (fun e => e ▸ hq), .inl⟩
  let R := fun j j' => (j = j' ∧ seg j = 1) ∨ (j = i ∧ j' = i')
  have lift : ∀ xs ys : List (List Nat), Zip (Zip R) xs ys →
      RowSim R (xs.map fun b => b.map fun j => (j, true)) (ys.map fun b => b.map fun j => (j, true)) :=
    fun _ _ hz => Zip.map (fun _ _ hb => Zip.map (fun _ _ hj => ⟨rfl, fun _ => hj⟩) hb) hz
  have hist : Zip (Zip R) ((List.range (hub seg B nb)).map fun b => (block B b).filter fun j => seg j == 1)
      ((List.range (hub seg B nb)).map fun b => (block B b).filter fun j => seg j == 1) :=
    Zip.refl_mem _ fun b hb => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact Zip.refl_mem _ fun j hj => .inl ⟨rfl, by simpa using (List.mem_filter.mp hj).2⟩
  refine run_sim hD.absorbs C (R := R) ?_ ?_ ?_ Ls t t' ?_ i i' (.inr ⟨rfl, rfl⟩)
  · intro q q' hq
    rw [clean_eq_vis, clean_eq_vis]
    apply lift
    rcases hq with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
    · have hlt := history_below_hub hB hq (hn q hq)
      rw [vis_train hB hw (by simp [hq]) (hn q hq), vis_train hB hw' (by simp [(hh q).mp hq]) (hn q hq),
        ← uh, List.map_congr_left fun b _ => same1 q hq b, List.map_congr_left fun b _ => same' q hq b]
      simp only [show ¬ hub seg B nb ≤ q / B by omega, ite_false, List.append_nil]
      exact hist
    · rw [vis_train hB hw (by simp [hi]) hin, vis_train hB hw' (by simp [hi']) hin', ← uh,
        List.map_congr_left (low q past), List.map_congr_left (low' q' past')]
      simp only [past, past', ite_true]
      exact Zip.append hist (.cons (.cons (.inr ⟨rfl, rfl⟩) .nil) .nil)
  all_goals
    rintro q q' (⟨rfl, hq⟩ | ⟨rfl, rfl⟩)
  · exact (same q hq).2.1
  · exact cand.2.1
  · exact (same q hq).2.2
  · exact cand.2.2
  · exact (same q hq).1
  · exact cand.1

-- Training and serving kernels agree on a request with no padded slot in a
-- history block (exact cancellation of masked terms assumed).
theorem train_eq_infer (hD : A.Drops) {seg : Nat → Int} {B nb : Nat} (hB : 0 < B)
    (hw : WellFormed seg) (full : ∀ j, j / B < hub seg B nb → seg j = 1)
    {pos : Nat → Nat} {upd : Nat → Bool} (Ls : List (Layer α d)) {h : Nat → Fin d.D → α}
    (i : Nat) (h0 : seg i ≠ 0) (hn : i / B < nb)
    (t : Tame A C (fun i => clean (trainRow seg B nb i)) pos upd Ls h)
    (t' : Tame A C (fun i => clean (inferRow seg B nb i)) pos upd Ls h) :
    run A C (trainRow seg B nb) pos upd Ls h i = run A C (inferRow seg B nb) pos upd Ls h i := by
  rw [run_clean hD C (trainRow seg B nb), run_clean hD C (inferRow seg B nb)]
  refine run_sim hD.absorbs C (R := fun j j' => j = j' ∧ seg j ≠ 0 ∧ j / B < nb) ?_ ?_ ?_ Ls t t' ?_
    i i ⟨rfl, h0, hn⟩
  · rintro q _ ⟨rfl, q0, qn⟩
    rw [clean_eq_vis, clean_eq_vis, ← kernels_agree hB hw q0 qn full]
    refine Zip.refl_mem _ fun b hb => Zip.refl_mem _ fun e he => ⟨rfl, fun _ => ⟨rfl, ?_⟩⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hr : ∃ b ∈ vis (inferRow seg B nb q), j ∈ b :=
      kernels_agree hB hw q0 qn full ▸ ⟨c, hc, hj⟩
    rcases (infer_reads_iff hB hw q0 qn).mp hr with h | rfl
    · exact ⟨by simp [full j h], Nat.lt_of_lt_of_le h (hub_le _ _ _)⟩
    · exact ⟨q0, qn⟩
  all_goals rintro q _ ⟨rfl, _⟩; rfl

-- Tokens a candidate-only layer writes: candidates, plus the user token if configured.
def updates (seg : Nat → Int) (user : Bool) (i : Nat) : Bool := seg i == -1 || (user && i == 0)

theorem historyLen_congr {v v' : Nat → Bool} {pre start : Nat} (h : ∀ j, j < start → v j = v' j) :
    historyLen v pre start = historyLen v' pre start := by
  unfold historyLen
  rw [List.filter_congr fun j hj => by rw [h j (List.mem_range.mp hj)]]

theorem ropePos_congr {v v' : Nat → Bool} {pre start i : Nat} (h : ∀ j, j < start → v j = v' j)
    (hi : v i = v' i) : ropePos v pre start i = ropePos v' pre start i := by
  simp only [ropePos, historyLen_congr h, hi]

-- Whole requests, with the source's segment IDs, RoPE positions and layer tail.
-- v and v' mark real tokens, x and x' are input embeddings.
theorem request_isolation_train (hA : A.MaskAbsorbs) {B nb pre start i : Nat} (hB : 0 < B)
    {v v' : Nat → Bool} {x x' : Nat → Fin d.D → α} (user : Bool)
    (hv : ∀ j, j < start → v j = v' j) (hx : ∀ j, j < start → v j = true → x j = x' j)
    (hc : start ≤ i) (vi : v i = true) (vi' : v' i = true) (xi : x i = x' i)
    (fit : i < nb * B) (Ls : List (Layer α d))
    (t : Tame A C (trainRow (segmentIds v start false) B nb) (ropePos v pre start)
      (updates (segmentIds v start false) user) Ls x)
    (t' : Tame A C (trainRow (segmentIds v' start false) B nb) (ropePos v' pre start)
      (updates (segmentIds v' start false) user) Ls x') :
    run A C (trainRow (segmentIds v start false) B nb) (ropePos v pre start)
      (updates (segmentIds v start false) user) Ls x i =
    run A C (trainRow (segmentIds v' start false) B nb) (ropePos v' pre start)
      (updates (segmentIds v' start false) user) Ls x' i := by
  have ci := (candidate_iff v start i false).mpr ⟨hc, vi⟩
  have ci' := (candidate_iff v' start i false).mpr ⟨hc, vi'⟩
  refine train_isolation C hA hB (segmentIds_wf _ _ _) (segmentIds_wf _ _ _) ?_ (ci.trans ci'.symm)
    (by simp [ci]) ?_ Ls ?_ t t'
  · intro j; rw [history_iff, history_iff]
    exact ⟨fun h => ⟨h.1, hv j h.1 ▸ h.2⟩, fun h => ⟨h.1, (hv j h.1).symm ▸ h.2⟩⟩
  · intro j hj
    rw [Nat.div_lt_iff_lt_mul hB]
    rcases hj with h | rfl
    · have := ((history_iff _ _ _).mp h).1; omega
    · exact fit
  · intro j hj
    rcases hj with h | rfl
    · have ⟨a, b⟩ := (history_iff _ _ _).mp h
      have h' := (history_iff v' start j).mpr ⟨a, hv j a ▸ b⟩
      exact ⟨hx j a b, ropePos_congr hv (hv j a), by simp only [updates, h, h']⟩
    · exact ⟨xi, ropePos_congr hv (vi.trans vi'.symm), by simp only [updates, ci, ci']⟩

-- Serving. The boundary must be a multiple of the block, and padded history
-- slots must hold the same embeddings.
theorem request_isolation_infer (hA : A.MaskAbsorbs) {B nb pre start i : Nat} (hB : 0 < B)
    (aligned : B ∣ start) {v v' : Nat → Bool} {x x' : Nat → Fin d.D → α} (user : Bool)
    (hv : ∀ j, j < start → v j = v' j) (hx : ∀ j, j < start → x j = x' j)
    (hc : start ≤ i) (vi : v i = true) (vi' : v' i = true) (xi : x i = x' i)
    (fit : i < nb * B) (Ls : List (Layer α d))
    (t : Tame A C (inferRow (segmentIds v start false) B nb) (ropePos v pre start)
      (updates (segmentIds v start false) user) Ls x)
    (t' : Tame A C (inferRow (segmentIds v' start false) B nb) (ropePos v' pre start)
      (updates (segmentIds v' start false) user) Ls x') :
    run A C (inferRow (segmentIds v start false) B nb) (ropePos v pre start)
      (updates (segmentIds v start false) user) Ls x i =
    run A C (inferRow (segmentIds v' start false) B nb) (ropePos v' pre start)
      (updates (segmentIds v' start false) user) Ls x' i := by
  have ci := (candidate_iff v start i false).mpr ⟨hc, vi⟩
  have ci' := (candidate_iff v' start i false).mpr ⟨hc, vi'⟩
  have low : ∀ j, j < start → segmentIds v start false j = segmentIds v' start false j := by
    intro j hj; simp only [segmentIds, hv j hj]
  refine infer_isolation_aligned C hA hB aligned (fun j h => ((history_iff _ _ _).mp h).1)
    (segmentIds_wf _ _ _) (segmentIds_wf _ _ _) ?_ (ci.trans ci'.symm)
    (by simp [ci]) ((Nat.div_lt_iff_lt_mul hB).mpr fit) Ls ?_ t t'
  · intro j; rw [history_iff, history_iff]
    exact ⟨fun h => ⟨h.1, hv j h.1 ▸ h.2⟩, fun h => ⟨h.1, (hv j h.1).symm ▸ h.2⟩⟩
  · intro j hj
    rcases hj with h | rfl
    · exact ⟨low j h, hx j h, ropePos_congr hv (hv j h), by simp only [updates, low j h]⟩
    · exact ⟨ci.trans ci'.symm, xi, ropePos_congr hv (vi.trans vi'.symm),
        by simp only [updates, ci, ci']⟩

-- Below the quickstart boundary the unaligned layout still isolates. Two requests with
-- the same user and events, any other candidates, give candidate i the same output.
-- `same` covers the slots of block 0, padded ones included, and token i.
theorem quickstart_isolated_below (hA : A.MaskAbsorbs) (up : Nat → Bool) (events : List Bool)
    (short : windowValid 128 events ≤ 126) {c c' i : Nat} (hc : c ≤ 16)
    (hi : 130 ≤ i ∧ i < 130 + c) (hi' : i < 130 + c') {x x' : Nat → Fin d.D → α}
    (same : ∀ j, j < 128 ∨ j = i → x j = x' j) (user : Bool) (Ls : List (Layer α d)) :
    let v := quickMask up events c
    let v' := quickMask up events c'
    let seg := segmentIds v 130 false
    let seg' := segmentIds v' 130 false
    Tame A C (inferRow seg 128 2) (ropePos v 2 130) (updates seg user) Ls x →
    Tame A C (inferRow seg' 128 2) (ropePos v' 2 130) (updates seg' user) Ls x' →
    run A C (inferRow seg 128 2) (ropePos v 2 130) (updates seg user) Ls x i =
    run A C (inferRow seg' 128 2) (ropePos v' 2 130) (updates seg' user) Ls x' i := by
  intro v v' seg seg' t t'
  have low : ∀ j, j < 130 → v j = v' j := by
    intro j hj; simp only [v, v', servedMask]
    split <;> rfl
  have valid : ∀ k, 130 ≤ i ∧ i < 130 + k → quickMask up events k i = true := by
    intro k hk
    simp only [servedMask]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp; omega
  have vi : v i = v' i := (valid c hi).trans (valid c' ⟨hi.1, hi'⟩).symm
  have ci := (candidate_iff v 130 i false).mpr ⟨hi.1, valid c hi⟩
  have low' : ∀ j, j < 130 ∨ j = i → seg j = seg' j := by
    rintro j (hj | rfl)
    · simp only [seg, seg', segmentIds, low j hj]
    · simp only [seg, seg', segmentIds, vi]
  have hh : ∀ j, seg j = 1 ↔ seg' j = 1 := by
    intro j; simp only [seg, seg', history_iff]
    exact ⟨fun h => ⟨h.1, low j h.1 ▸ h.2⟩, fun h => ⟨h.1, (low j h.1).symm ▸ h.2⟩⟩
  have hub1 : hub seg 128 2 ≤ 1 := by
    rcases Nat.eq_zero_or_pos (hub seg 128 2) with h | h
    · omega
    · obtain ⟨k, hk, e⟩ := hub_witness (by decide) h
      have ⟨a, b⟩ := (history_iff v 130 k).mp e
      have : k < 128 := by
        simp only [v, servedMask] at b
        split at b
        · omega
        · have := of_decide_eq_true b; omega
      omega
  refine infer_isolation C hA (by decide) (segmentIds_wf _ _ _) (segmentIds_wf _ _ _) hh
    (low' i (.inr rfl)) (by rw [ci]; decide) (by omega) Ls ?_ t t'
  intro j hj
  have hj' : j < 128 ∨ j = i := hj.imp (fun h => by have : j / 128 < hub seg 128 2 := h; omega) id
  have s := low' j (hj'.imp (fun h => by omega) id)
  refine ⟨s, same j hj', ropePos_congr low ?_, by simp only [updates, s]⟩
  rcases hj' with h | rfl
  · exact low j (by omega)
  · exact vi

/-! ## Output head. recsys_model.py:6135-6161 -/

-- Final norm, unembedding, output scale, optional cap, then log_sigmoid as `act`.
def scores (A : Arith α) (C : Config α d) {V : Nat} (gain : Fin d.D → α)
    (unembed : Fin d.D → Fin V → α) (scale : α) (cap act : α → α) (h : Nat → Fin d.D → α)
    (i : Nat) (a : Fin V) : α :=
  act (cap (A.mul (sumOver A d.D fun c => A.mul (norm A C gain (h i) c) (unembed c a)) scale))

theorem scores_congr {V : Nat} (gain : Fin d.D → α) (un : Fin d.D → Fin V → α) (sc : α)
    (cap act : α → α) {h h' : Nat → Fin d.D → α} {i i' : Nat} (e : h i = h' i') :
    scores A C gain un sc cap act h i = scores A C gain un sc cap act h' i' := by
  funext a; simp only [scores, e]

end forward

/-! ## The block loop computes softmax

Over any field with a map E satisfying E(a+b) = E a · E b and E a ≠ 0, the
running-max recurrence returns Σ E(x)v / Σ E(x), whatever maxima it picks. -/
section softmax
open Lean.Grind
variable {F : Type} [Field F]

def fsum (xs : List F) : F := xs.foldr (· + ·) 0

theorem fsum_append (xs ys : List F) : fsum (xs ++ ys) = fsum xs + fsum ys := by
  induction xs with
  | nil => simp only [fsum, List.nil_append, List.foldr_nil]; grind
  | cons a xs ih => simp only [fsum, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem fsum_mul (c : F) (xs : List β) (f : β → F) :
    fsum (xs.map fun x => c * f x) = c * fsum (xs.map f) := by
  induction xs with
  | nil => simp only [fsum, List.map_nil, List.foldr_nil]; grind
  | cons a xs ih => simp only [fsum, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]; grind

-- One step of the recurrence, on (value, logit) pairs, with new maximum m'.
def onlineStep (E : F → F) (s : F × F × F) (b : F × List (F × F)) : F × F × F :=
  let m' := b.1
  (s.1 * E (s.2.2 - m') + fsum (b.2.map fun e => E (e.2 - m') * e.1),
   s.2.1 * E (s.2.2 - m') + fsum (b.2.map fun e => E (e.2 - m')), m')

theorem online_invariant (E : F → F) (hE : ∀ a b, E (a + b) = E a * E b)
    (bs : List (F × List (F × F))) : ∀ (seen : List (F × F)) (m : F),
    let s := bs.foldl (onlineStep E)
      (E (-m) * fsum (seen.map fun e => E e.2 * e.1), E (-m) * fsum (seen.map fun e => E e.2), m)
    let all := seen ++ bs.flatMap (·.2)
    s.1 = E (-s.2.2) * fsum (all.map fun e => E e.2 * e.1) ∧
    s.2.1 = E (-s.2.2) * fsum (all.map fun e => E e.2) := by
  induction bs with
  | nil => intro seen m; simp
  | cons b bs ih =>
    intro seen m
    obtain ⟨m', b⟩ := b
    have shift : ∀ x, E (x - m') = E (-m') * E x := fun x => by rw [← hE]; congr 1; grind
    have carry : E (-m) * E (m - m') = E (-m') := by rw [← hE]; congr 1; grind
    have := ih (seen ++ b) m'
    simp only [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    have e : onlineStep E (E (-m) * fsum (seen.map fun e => E e.2 * e.1),
        E (-m) * fsum (seen.map fun e => E e.2), m) (m', b) =
        (E (-m') * fsum ((seen ++ b).map fun e => E e.2 * e.1),
          E (-m') * fsum ((seen ++ b).map fun e => E e.2), m') := by
      simp only [onlineStep, List.map_append, fsum_append, Prod.mk.injEq, and_true]
      have h1 : (b.map fun e => E (e.2 - m') * e.1) = b.map fun e => E (-m') * (E e.2 * e.1) :=
        List.map_congr_left fun e _ => by rw [shift]; grind
      have h2 : (b.map fun e => E (e.2 - m')) = b.map fun e => E (-m') * E e.2 :=
        List.map_congr_left fun e _ => shift _
      rw [h1, h2, fsum_mul, fsum_mul]
      constructor <;> grind
    rw [e]; exact this

theorem online_softmax (E : F → F) (hE : ∀ a b, E (a + b) = E a * E b) (h0 : ∀ a, E a ≠ 0)
    (bs : List (F × List (F × F))) (m : F)
    (pos : fsum ((bs.flatMap (·.2)).map fun e => E e.2) ≠ 0) :
    let s := bs.foldl (onlineStep E) (0, 0, m)
    s.1 / s.2.1 = fsum ((bs.flatMap (·.2)).map fun e => E e.2 * e.1) /
      fsum ((bs.flatMap (·.2)).map fun e => E e.2) := by
  have := online_invariant E hE bs [] m
  simp only [List.map_nil, List.nil_append, fsum, List.foldr_nil] at this
  rw [show E (-m) * (0 : F) = 0 by grind] at this
  simp only [fsum] at pos ⊢
  rw [this.1, this.2]
  have := h0 (-(bs.foldl (onlineStep E) (0, 0, m)).2.2)
  grind

-- So neither the block partition nor the maxima matter.
theorem online_partition_free (E : F → F) (hE : ∀ a b, E (a + b) = E a * E b) (h0 : ∀ a, E a ≠ 0)
    (bs bs' : List (F × List (F × F))) (m m' : F)
    (h : bs.flatMap (·.2) = bs'.flatMap (·.2))
    (pos : fsum ((bs.flatMap (·.2)).map fun e => E e.2) ≠ 0) :
    (bs.foldl (onlineStep E) (0, 0, m)).1 / (bs.foldl (onlineStep E) (0, 0, m)).2.1 =
    (bs'.foldl (onlineStep E) (0, 0, m')).1 / (bs'.foldl (onlineStep E) (0, 0, m')).2.1 := by
  rw [online_softmax E hE h0 bs m pos, online_softmax E hE h0 bs' m' (h ▸ pos), h]

end softmax

/-! ## Training losses. loss_recsys.py, over exact rationals

`bce` values are inputs: log-sigmoid is a primitive, constrained only by its sign. -/
section losses

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem div_le' {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have := Rat.lt_div_iff (a := c) (b := a) hb
  rw [← Rat.not_lt, ← Rat.not_lt, this]

theorem div_lt_div' {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  rw [Rat.div_lt_iff hb]
  have : c / d * b = c * b / d := by simp only [Rat.div_def]; grind
  rw [this, Rat.lt_div_iff hd]; exact h

def total (xs : List Rat) : Rat := xs.foldr (· + ·) 0

theorem total_append (xs ys : List Rat) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp only [total, List.nil_append, List.foldr_nil]; grind
  | cons a xs ih => simp only [total, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem total_mul (c : Rat) (xs : List β) (f : β → Rat) :
    total (xs.map fun x => c * f x) = c * total (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem total_nonneg (xs : List β) (f : β → Rat) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h a (by simp)
    simp only [total, List.map_cons, List.foldr_cons] at *; grind

theorem total_le (xs : List β) (f g : β → Rat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total (xs.map f) ≤ total (xs.map g) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h a (by simp)
    simp only [total, List.map_cons, List.foldr_cons] at *; grind

def ind (b : Bool) : Rat := if b then 1 else 0

-- optax.sigmoid_binary_cross_entropy, with ls = log_sigmoid x and ls' = log_sigmoid (-x)
def bce (y ls ls' : Rat) : Rat := -y * ls - (1 - y) * ls'

theorem bce_nonneg {y ls ls' : Rat} (hy : 0 ≤ y ∧ y ≤ 1) (h : ls ≤ 0) (h' : ls' ≤ 0) :
    0 ≤ bce y ls ls' := by
  have a := Rat.mul_nonneg hy.1 (show 0 ≤ -ls by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 1 - y by grind) (show 0 ≤ -ls' by grind)
  unfold bce; grind

-- One candidate row: padding bit, sample weight, and (head mask, BCE) per action.
structure Example where
  real : Bool
  weight : Rat
  heads : List (Bool × Rat)

def Example.loss (e : Example) : Rat :=
  total (e.heads.map fun h => h.2 * (ind e.real * ind h.1) * e.weight)

def rowWeight (xs : List Example) : Rat := total (xs.map fun e => ind e.real * e.weight)

-- multihot_loss_compute, before and after the normalizer is chosen
def multihotWith (n : Rat) (xs : List Example) : Rat :=
  total (xs.map Example.loss) / (n + 1 / 10000000000)

def multihot (xs : List Example) : Rat := multihotWith (rowWeight xs) xs

theorem padded_row_loss (e : Example) (h : e.real = false) : e.loss = 0 := by
  have : ∀ hs : List (Bool × Rat),
      total (hs.map fun h => h.2 * (ind false * ind h.1) * e.weight) = 0 := by
    intro hs; induction hs with
    | nil => rfl
    | cons a hs ih => simp only [total, List.map_cons, List.foldr_cons, ind] at ih ⊢; grind
  unfold Example.loss; rw [h]; exact this _

-- Padded candidates change neither numerator nor denominator.
theorem multihot_padding (xs ys : List Example) (e : Example) (h : e.real = false) :
    multihot (xs ++ e :: ys) = multihot (xs ++ ys) := by
  have a : rowWeight (xs ++ e :: ys) = rowWeight (xs ++ ys) := by
    simp only [rowWeight, List.map_append, List.map_cons, total_append]
    simp only [total, List.foldr_cons, h, ind]; grind
  have b : total ((xs ++ e :: ys).map Example.loss) = total ((xs ++ ys).map Example.loss) := by
    simp only [List.map_append, List.map_cons, total_append]
    simp only [total, List.foldr_cons, padded_row_loss e h]; grind
  simp only [multihot, multihotWith, a, b]

-- A masked action head contributes nothing, whatever its logit.
theorem masked_head (r : Bool) (w x y : Rat) (hs ks : List (Bool × Rat)) :
    (Example.mk r w (hs ++ (false, x) :: ks)).loss = (Example.mk r w (hs ++ (false, y) :: ks)).loss := by
  simp only [Example.loss, List.map_append, List.map_cons, total_append]
  simp only [total, List.foldr_cons, ind]; grind

theorem multihot_nonneg (xs : List Example)
    (h : ∀ e ∈ xs, 0 ≤ e.weight ∧ ∀ x ∈ e.heads, 0 ≤ x.2) : 0 ≤ multihot xs := by
  have hi : ∀ b, 0 ≤ ind b := by intro b; cases b <;> simp [ind] <;> grind
  apply div_nonneg'
  · apply total_nonneg; intro e he
    apply total_nonneg; intro x hx
    exact Rat.mul_nonneg (Rat.mul_nonneg ((h e he).2 x hx) (Rat.mul_nonneg (hi _) (hi _))) (h e he).1
  · have := total_nonneg xs (fun e => ind e.real * e.weight)
      fun e he => Rat.mul_nonneg (hi _) (h e he).1
    simp only [rowWeight]; grind

theorem multihot_empty (xs : List Example) (h : ∀ e ∈ xs, e.real = false) : multihot xs = 0 := by
  have : total (xs.map Example.loss) = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have := ih fun e he => h e (by simp [he])
      simp only [total, List.map_cons, List.foldr_cons] at this ⊢
      rw [this, padded_row_loss a (h a (by simp))]; grind
  simp only [multihot, multihotWith, this]; grind

-- The denominator counts candidates, not heads: the loss is a sum over actions.
theorem multihot_sums_heads :
    multihot [⟨true, 1, [(true, 1), (true, 1), (true, 1)]⟩] =
      3 * multihot [⟨true, 1, [(true, 1)]⟩] := by decide +kernel

-- loss_inputs_and_normalizers: with one normalizer for the whole batch, summing
-- microbatch losses gives the full-batch loss.
theorem microbatch_sum (n : Rat) (xs ys : List Example) :
    multihotWith n (xs ++ ys) = multihotWith n xs + multihotWith n ys := by
  simp only [multihotWith, List.map_append, total_append]; grind

-- Averaging separately normalized microbatches does not.
theorem microbatch_mean_differs :
    let xs := [Example.mk true 1 [(true, 4)]]
    let ys := [Example.mk true 1 [(true, 1)], ⟨true, 1, [(true, 1)]⟩, ⟨true, 1, [(true, 1)]⟩]
    multihot (xs ++ ys) < (multihot xs + multihot ys) / 2 := by decide +kernel

def rmax (a b : Rat) : Rat := if a ≤ b then b else a
def rmin (a b : Rat) : Rat := if a ≤ b then a else b
def clip (lo hi x : Rat) : Rat := rmin (rmax x lo) hi
def rabs (x : Rat) : Rat := if 0 ≤ x then x else -x

-- continuous_loss_compute: (error, weight) pairs
def weighted (n : Rat) (xs : List (Rat × Rat)) : Rat :=
  total (xs.map fun e => e.1 * e.2) / rmax n 1

theorem weighted_bounds (xs : List (Rat × Rat)) (M : Rat)
    (hw : ∀ e ∈ xs, 0 ≤ e.2) (he : ∀ e ∈ xs, 0 ≤ e.1 ∧ e.1 ≤ M) (hM : 0 ≤ M) :
    0 ≤ weighted (total (xs.map (·.2))) xs ∧ weighted (total (xs.map (·.2))) xs ≤ M := by
  have hp : 0 < rmax (total (xs.map (·.2))) 1 := by unfold rmax; split <;> grind
  constructor
  · exact div_nonneg' (total_nonneg _ _ fun e h => Rat.mul_nonneg (he e h).1 (hw e h)) hp
  · rw [weighted, div_le' hp]
    have a : total (xs.map fun e => e.1 * e.2) ≤ total (xs.map fun e => M * e.2) :=
      total_le _ _ _ fun e h => Rat.mul_le_mul_of_nonneg_right (he e h).2 (hw e h)
    rw [total_mul] at a
    have b : total (xs.map (·.2)) ≤ rmax (total (xs.map (·.2))) 1 := by unfold rmax; split <;> grind
    exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left b hM)

-- Below a total weight of 1 the max(·, 1) guard shrinks the mean.
theorem weighted_guard : weighted (1/2) [(1, 1/2)] = 1/2 := by decide +kernel

theorem label_range (s x : Rat) (hs : 0 < s) : 0 ≤ clip 0 s x / s ∧ clip 0 s x / s ≤ 1 := by
  have h : 0 ≤ clip 0 s x ∧ clip 0 s x ≤ s := by
    unfold clip rmin rmax; constructor <;> (repeat' split) <;> grind
  exact ⟨div_nonneg' h.1 hs, (div_le' hs).mpr (by grind)⟩

def huber (x : Rat) : Rat := if rabs x ≤ 1 then 1/2 * (rabs x * rabs x) else rabs x - 1/2

theorem huber_bounds (x : Rat) :
    0 ≤ huber x ∧ huber x ≤ 1/2 * (x * x) ∧ huber x ≤ rabs x := by
  have sq : rabs x * rabs x = x * x := by unfold rabs; split <;> grind
  have ha : 0 ≤ rabs x := by unfold rabs; split <;> grind
  have h1 := Rat.mul_nonneg ha ha
  unfold huber
  split
  · rename_i h
    have h2 := Rat.mul_nonneg ha (show 0 ≤ 1 - rabs x by grind)
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · rename_i h
    have h2 := Rat.mul_nonneg (show 0 ≤ rabs x - 1 by grind) (show 0 ≤ rabs x - 1 by grind)
    refine ⟨?_, ?_, ?_⟩ <;> grind

-- Multiplying by a zero weight does not hide a NaN (`none`) label.
def nmul (a b : Option Rat) : Option Rat := do pure ((← a) * (← b))
theorem nan_label_escapes_mask : nmul none (some 0) = none := rfl

/-! request_relative: a label minus the mean of the request's other valid labels. -/
def relative (xs : List (Bool × Rat)) (e : Bool × Rat) : Rat :=
  let v := fun e : Bool × Rat => if e.1 then e.2 else 0
  let n := total (xs.map fun e => ind e.1)
  v e - (total (xs.map v) - v e) / rmax (n - ind e.1) 1

theorem relative_sum_zero (xs : List (Bool × Rat)) (all : ∀ e ∈ xs, e.1 = true)
    (h2 : 2 ≤ total (xs.map fun e => ind e.1)) : total (xs.map (relative xs)) = 0 := by
  generalize hn : total (xs.map fun e => ind e.1) = n at h2
  generalize hS : total (xs.map fun e : Bool × Rat => if e.1 then e.2 else 0) = S
  have e1 : xs.map (relative xs) = xs.map fun e => (n / (n-1)) * (if e.1 then e.2 else 0) +
      (-(S / (n-1))) * ind e.1 := by
    apply List.map_congr_left; intro e he
    have i1 : ind true = 1 := rfl
    have : rmax (n - 1) 1 = n - 1 := by unfold rmax; split <;> grind
    simp only [relative, hn, hS, i1, this, all e he, ite_true]; grind
  have add : ∀ (ys : List (Bool × Rat)) (f g : Bool × Rat → Rat),
      total (ys.map fun e => f e + g e) = total (ys.map f) + total (ys.map g) := by
    intro ys f g; induction ys with
    | nil => simp only [total, List.map_nil, List.foldr_nil]; grind
    | cons a ys ih => simp only [total, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]; grind
  rw [e1, add, total_mul, total_mul, hn, hS]; grind

/-! CREAD decode at power 1, scale 1: Σ σ(z_k)(t_k - t_{k-1}). recsys_model.py:4801-4845 -/
def cread : Rat → List (Rat × Rat) → Rat
  | _, [] => 0
  | prev, (p, t) :: r => p * (t - prev) + cread t r

theorem cread_bounds : ∀ (r : List (Rat × Rat)) (prev top : Rat), prev ≤ top →
    (∀ e ∈ r, 0 ≤ e.1 ∧ e.1 ≤ 1) → (r.map (·.2)).Pairwise (· ≤ ·) →
    (∀ e ∈ r, prev ≤ e.2 ∧ e.2 ≤ top) → 0 ≤ cread prev r ∧ cread prev r ≤ top - prev
  | [], prev, top, h, _, _, _ => by simp only [cread]; constructor <;> grind
  | (p, t) :: r, prev, top, h, hp, hs, ht => by
    have ⟨a, b⟩ := hp (p, t) (by simp)
    have ⟨c, d⟩ := ht (p, t) (by simp)
    rw [List.map_cons, List.pairwise_cons] at hs
    have ih := cread_bounds r t top d (fun e he => hp e (by simp [he])) hs.2
      fun e he => ⟨hs.1 e.2 (List.mem_map.mpr ⟨e, he, rfl⟩), (ht e (by simp [he])).2⟩
    simp only at a b c d
    have h1 := Rat.mul_nonneg a (show 0 ≤ t - prev by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 - p by grind) (show 0 ≤ t - prev by grind)
    simp only [cread]; constructor <;> grind

-- Targets gt > t_k are nested, so exact targets decode to the largest threshold passed.
theorem cread_targets_nested (gt t t' : Rat) (h : t ≤ t') (h' : gt > t') : gt > t := by grind

end losses

/-! ## Logit caps and the training step -/
section optimizer

-- cap_method "soft_sign"
def softSign (c x : Rat) : Rat := x / (1 + rabs x / c)

theorem softSign_den {c : Rat} (hc : 0 < c) (x : Rat) : 0 < 1 + rabs x / c := by
  have : 0 ≤ rabs x / c := div_nonneg' (by unfold rabs; split <;> grind) hc
  grind

theorem softSign_bound {c : Rat} (hc : 0 < c) (x : Rat) : -c < softSign c x ∧ softSign c x < c := by
  have h := softSign_den hc x
  have hx : -(rabs x) ≤ x ∧ x ≤ rabs x := by unfold rabs; split <;> constructor <;> grind
  have e : c * (1 + rabs x / c) = c + rabs x := by grind
  constructor
  · unfold softSign; rw [Rat.lt_div_iff h]; grind
  · unfold softSign; rw [Rat.div_lt_iff h]; grind

-- The cap never reorders two logits.
theorem softSign_strict {c : Rat} (hc : 0 < c) {x y : Rat} (h : x < y) :
    softSign c x < softSign c y := by
  apply div_lt_div' (softSign_den hc x) (softSign_den hc y)
  have key : x * rabs y ≤ y * rabs x := by
    unfold rabs
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, ite_true, ite_false]
    · grind
    · grind
    · have := Rat.mul_nonneg hy (show 0 ≤ -x by grind); grind
    · grind
  have : x * rabs y / c ≤ y * rabs x / c := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right key (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  grind

/-! reference/train_step.py:85-164. Dense and embedding updates are gated separately. -/
structure TrainState (P O T S : Type) where
  params : P
  opt : O
  table : T
  acc : S

def trainStep (denseOk embOk : Bool) (new old : TrainState P O T S) : TrainState P O T S :=
  { params := if denseOk then new.params else old.params
    opt := if denseOk then new.opt else old.opt
    table := if embOk then new.table else old.table
    acc := if embOk then new.acc else old.acc }

theorem invalid_step_keeps_state (new old : TrainState P O T S) :
    trainStep false false new old = old := rfl

-- A rejected dense gradient does not by itself stop the embedding write.
theorem dense_reject_still_writes (new old : TrainState P O T S) :
    (trainStep false true new old).params = old.params ∧
    (trainStep false true new old).table = new.table := ⟨rfl, rfl⟩

/-! Row-wise Adagrad. rowwise_adagrad.py:245-345 -/
def writeRows (t : Nat → β) (w : List (Nat × β)) : Nat → β :=
  w.foldl (fun t e i => if i = e.1 then e.2 else t i) t

theorem untouched_rows (w : List (Nat × β)) (t : Nat → β) (i : Nat) (h : ∀ e ∈ w, e.1 ≠ i) :
    writeRows t w i = t i := by
  induction w generalizing t with
  | nil => rfl
  | cons e w ih =>
    have := ih (fun j => if j = e.1 then e.2 else t j) fun x hx => h x (by simp [hx])
    simp only [writeRows, List.foldl_cons] at this ⊢
    rw [this]; simp [Ne.symm (h e (by simp))]

def meanSq (g : List Rat) : Rat := total (g.map fun x => x * x) / g.length

-- s is the square root the kernel computes: s ≥ 0, s² = decayed accumulator + mean g².
def adagradUpdate (lr eps s g : Rat) : Rat := -lr * (1 / (s + eps)) * g

theorem mem_le_total (g : List Rat) (x : Rat) (hx : x ∈ g) :
    x * x ≤ total (g.map fun x => x * x) := by
  induction g with
  | nil => simp at hx
  | cons a g ih =>
    have nn : ∀ y : Rat, 0 ≤ y * y := fun y => by
      by_cases h : 0 ≤ y
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ -y by grind); grind
    have := total_nonneg g (fun x => x * x) fun y _ => nn y
    simp only [total, List.map_cons, List.foldr_cons] at ih this ⊢
    rcases List.mem_cons.mp hx with rfl | h
    · grind
    · have := ih h; have := nn a; grind

-- |update| ≤ lr·√width for any gradient, however large.
theorem adagrad_step_bound (lr eps s acc : Rat) (g : List Rat) (x : Rat) (hx : x ∈ g)
    (he : 0 < eps) (hs : 0 ≤ s) (ha : 0 ≤ acc) (sq : s * s = acc + meanSq g) :
    adagradUpdate lr eps s x * adagradUpdate lr eps s x ≤ lr * lr * g.length := by
  have hp : 0 < s + eps := by grind
  have hl : (0 : Rat) < g.length := by
    have : 0 < g.length := List.length_pos_of_mem hx
    exact_mod_cast this
  have h1 : x * x ≤ g.length * (s * s) := by
    have a := mem_le_total g x hx
    have b : g.length * meanSq g = total (g.map fun x => x * x) := by unfold meanSq; grind
    have c := Rat.mul_nonneg (Rat.le_of_lt hl) ha
    rw [sq, Rat.mul_add, b]
    exact Rat.le_trans a (by grind)
  have h2 : s * s ≤ (s + eps) * (s + eps) := by
    have a := Rat.mul_nonneg hs (Rat.le_of_lt he)
    have b := Rat.mul_nonneg (Rat.le_of_lt he) (Rat.le_of_lt he)
    grind
  have h3 : x * x ≤ g.length * ((s + eps) * (s + eps)) :=
    Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hl))
  have h4 : x * x / ((s + eps) * (s + eps)) ≤ g.length := (div_le' (Rat.mul_pos hp hp)).mpr h3
  have h5 : 0 ≤ lr * lr := by
    by_cases h : 0 ≤ lr
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -lr by grind) (show 0 ≤ -lr by grind); grind
  have h6 := Rat.mul_le_mul_of_nonneg_left h4 h5
  have e : adagradUpdate lr eps s x * adagradUpdate lr eps s x =
      lr * lr * (x * x / ((s + eps) * (s + eps))) := by unfold adagradUpdate; grind
  rw [e]; exact h6

theorem adagrad_descends (lr eps s x : Rat) (hl : 0 < lr) (hp : 0 < s + eps) :
    adagradUpdate lr eps s x * x ≤ 0 := by
  have a : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind
  have b := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hl) (div_nonneg' (a := 1) (by decide) hp)) a
  unfold adagradUpdate; grind

-- optim.py:191-210
def clipScale (cap n : Rat) : Rat := if n < cap then 1 else cap / rmax n (1/1000000)

theorem clipped_norm (cap n : Rat) (hc : 0 < cap) (hn : 0 ≤ n) :
    0 < clipScale cap n ∧ clipScale cap n ≤ 1 ∧ clipScale cap n * n ≤ cap := by
  have hp : 0 < rmax n (1/1000000) := by unfold rmax; split <;> grind
  have hr : n ≤ rmax n (1/1000000) := by unfold rmax; split <;> grind
  unfold clipScale; split
  · refine ⟨?_, ?_, ?_⟩ <;> grind
  · refine ⟨?_, (div_le' hp).mpr (by grind), ?_⟩
    · rw [Rat.div_def]; exact Rat.mul_pos hc (Rat.inv_pos.mpr hp)
    · have : n / rmax n (1/1000000) ≤ 1 := (div_le' hp).mpr (by grind)
      have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt hc)
      grind

end optimizer
/-! ## Witnesses: the hypotheses are satisfiable, and each one is needed

A toy arithmetic on ℚ with a nonconstant exp, and the same with NaN (`none`). -/

def toy : Arith Rat where
  zero := 0
  one := 1
  lowest := -1000
  sentinel := -1000
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  max := rmax
  neg := (- ·)
  exp x := if x ≤ -1000 then 0 else 1 / (1 + rabs x)
  rsqrt := fun _ => 1
  gelu := rmax 0
  cos := fun _ => 1
  sin := fun _ => 0
  isZero := (· == 0)
  sum := total
  maxl xs := xs.foldr rmax (-1000)
  tame := fun _ => True

theorem rmax_ge (a b : Rat) : a ≤ rmax a b ∧ b ≤ rmax a b := by
  unfold rmax; split <;> constructor <;> grind

theorem toy_drops : toy.Drops where
  weight a x := by
    have h1 := (rmax_ge x 1).2
    have h2 := (rmax_ge a (rmax x 1)).2
    simp only [toy]
    exact ite_eq_left (by grind)
  mul_zero v := by simp only [toy]; grind
  sum_zero xs ys := by
    simp only [toy, total_append]
    simp only [total, List.foldr_cons]; grind
  max_sentinel xs ys := by
    simp only [toy, List.foldr_append, List.foldr_cons]
    have : rmax (-1000) (ys.foldr rmax (-1000)) = ys.foldr rmax (-1000) := by
      have : (-1000 : Rat) ≤ ys.foldr rmax (-1000) := by
        cases ys with
        | nil => exact Rat.le_refl
        | cons a ys =>
          have lb : ∀ zs : List Rat, (-1000 : Rat) ≤ zs.foldr rmax (-1000) := by
            intro zs; induction zs with
            | nil => exact Rat.le_refl
            | cons b zs ih => exact Rat.le_trans ih (rmax_ge b _).2
          exact lb _
      unfold rmax at this ⊢; simp only [this, ite_true]
    rw [this]

theorem toy_absorbs : toy.MaskAbsorbs := toy_drops.absorbs

theorem toy_tame {d : Dims} (C : Config Rat d) (rows : Nat → Row) (pos : Nat → Nat)
    (upd : Nat → Bool) : ∀ (Ls : List (Layer Rat d)) (h : Nat → Fin d.D → Rat),
    Tame toy C rows pos upd Ls h
  | [], _ => trivial
  | _ :: Ls, _ => ⟨fun _ _ _ => trivial, toy_tame C rows pos upd Ls _⟩

def tiny : Dims := ⟨1, 1, 1, 1, 1⟩
def tinyC : Config Rat tiny := ⟨0, fun n => n, 1, id, false, fun _ _ => 0⟩
def tinyL : Layer Rat tiny :=
  { preAttn := fun _ => 1, qkv := fun _ _ => 1, qGain := fun _ _ _ => 1, kGain := fun _ _ => 1
    out := fun _ _ _ _ => 1, postAttn := none, preFfn := fun _ => 1, up := fun _ _ => 1
    down := fun _ _ => 1, postFfn := none, tail := false }

def tinyRun (rows : Nat → Row) (x : Nat → Rat) (i : Nat) : Rat :=
  run toy tinyC rows id (fun _ => true) [tinyL, tinyL] (fun j _ => x j) i ⟨0, by decide⟩

-- Block 2, one history token, so the boundary is unaligned. Changing candidate 1
-- moves candidate 2 under the inference kernel and not under the training kernel.
theorem unaligned_output_changes :
    let seg := segmentIds (fun i => decide (i < 3)) 1 false
    let x := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 1/2 else 0
    let y := fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1/2 else 0
    tinyRun (inferRow seg 2 2) x 2 ≠ tinyRun (inferRow seg 2 2) y 2 ∧
    tinyRun (trainRow seg 2 2) x 2 = tinyRun (trainRow seg 2 2) y 2 := by decide +kernel

-- Same request, aligned boundary, one padded history slot holding zeros. The two
-- kernels give different outputs because the zero key still takes softmax weight.
theorem padded_history_changes_output :
    let seg := segmentIds (fun i => decide (i = 0 ∨ i = 2)) 2 false
    let x := fun i => if i = 0 then 1 else if i = 2 then 1/2 else 0
    tinyRun (inferRow seg 2 2) x 2 ≠ tinyRun (trainRow seg 2 2) x 2 := by decide +kernel

-- A NaN value in a masked token reaches the output: 0 · NaN = NaN.
def lift1 (f : Rat → Rat) (a : Option Rat) : Option Rat := a.map f
def lift2 (f : Rat → Rat → Rat) (a b : Option Rat) : Option Rat := do pure (f (← a) (← b))

def nanToy : Arith (Option Rat) where
  zero := some 0
  one := some 1
  lowest := some (-1000)
  sentinel := some (-1000)
  add := lift2 toy.add
  sub := lift2 toy.sub
  mul := lift2 toy.mul
  div := lift2 toy.div
  max := lift2 toy.max
  neg := lift1 toy.neg
  exp := lift1 toy.exp
  rsqrt := lift1 toy.rsqrt
  gelu := lift1 toy.gelu
  cos := lift1 toy.cos
  sin := lift1 toy.sin
  isZero := (· == some 0)
  sum xs := (xs.mapM id).map toy.sum
  maxl xs := (xs.mapM id).map toy.maxl
  tame v := v.isSome

theorem nanToy_absorbs : nanToy.MaskAbsorbs := by
  intro a x v w hv hw
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hw
  cases a with
  | none => rfl
  | some a => cases x with
    | none => rfl
    | some x =>
      have := toy_absorbs a x v w trivial trivial
      simp only [nanToy, lift1, lift2] at *
      exact congrArg some this

theorem tame_is_needed :
    let row := trainRow (segmentIds (fun i => decide (i < 3)) 1 false) 4 1 2
    let val := fun (v : Option Rat) (j : Nat) (_ : Fin 1) => if j = 1 then v else some 1
    attend nanToy (fun _ => some 0) (val (some 5)) row 0 = some 1 ∧
    attend nanToy (fun _ => some 0) (val none) row 0 = none := by decide +kernel

/-! ## Optional candidate-set block. candidate_set_block.py:20-95, off by default -/

def candidateSetMask (key : Nat → Bool) (q k : Nat) : Bool := key k || q == k

theorem candidate_set_couples (key : Nat → Bool) (q k : Nat) (h : key k = true) :
    candidateSetMask key q k = true := by simp [candidateSetMask, h]

def candidateSetOut (scale : Rat) (queried : Bool) (x update : Rat) : Rat :=
  if queried then x + scale * update else x

-- residual_scale starts at 0, so the block starts as the identity.
theorem candidate_set_initial (b : Bool) (x u : Rat) : candidateSetOut 0 b x u = x := by
  unfold candidateSetOut; split <;> grind

theorem candidate_set_trained : candidateSetOut 1 true 0 1 ≠ candidateSetOut 1 true 0 2 := by
  decide +kernel

end Phoenix
