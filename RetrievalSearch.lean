import Retrieval

/-!
Phoenix two-tower search from scores to home-mixer candidates, at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

`Retrieval.lean` proves facts about each step. This file joins them: which table rows a request can
return, when an excluded row or a separate cold-start entry reaches the reply, what the fast and
sharded paths change, and how far int8 scoring can move the result.

Conventions are those of Retrieval.lean. Selection scores are `Int` ranks, so NaN is out of scope.
Int8 and mixture arithmetic is exact `Rat`. checks/RetrievalSearch.py runs the pinned source against
the executable definitions. notes/RetrievalSearch.md has the call trace, defaults and gaps.
-/
namespace ForYou.RetrievalSearch
open ForYou.Retrieval

/-! ## Masked selection over any row type -/
section Masking
variable {α : Type}

/-- `jnp.where(mask, scores, finfo.min)`. -/
def maskBy (floor : Int) (p : α → Bool) (s : α → Int) (a : α) : Int := if p a then s a else floor

/-- The type/user mask followed by the topic mask is one mask by their conjunction. -/
theorem mask_twice (floor : Int) (p q : α → Bool) (s : α → Int) :
    maskBy floor q (maskBy floor p s) = maskBy floor (fun a => p a && q a) s := by
  funext a; simp only [maskBy, Bool.and_eq_true]; by_cases h : p a <;> by_cases h' : q a <;> simp [h, h']

theorem countP_compl (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.countP_cons, List.length_cons]; cases p a <;> simp <;> omega

/-- A list in masked-score order is its allowed part followed by its excluded part. -/
theorem allowed_first {floor : Int} {p : α → Bool} {s : α → Int} {out : List α}
    (hf : ∀ a ∈ out, p a → floor < s a)
    (hs : out.Pairwise fun a b => maskBy floor p s b ≤ maskBy floor p s a) :
    out = out.filter p ++ out.filter (fun a => !p a) := by
  induction out with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    have ih := ih (fun b hb => hf b (by simp [hb])) hs.2
    cases h : p a with
    | true => simp only [List.filter_cons, h, ↓reduceIte, List.cons_append]; simpa using ih
    | false =>
      have none : l.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hp
        have h1 := hs.1 b hb
        have h2 := hf b (by simp [hb]) hp
        simp only [maskBy, hp, h] at h1
        simp at h1; omega
      rw [none, List.nil_append] at ih
      simp only [List.filter_cons, h, none]
      simpa using ih

/-- Cutting a top-k to a smaller size gives the smaller top-k. -/
theorem topK_take {s : α → Int} {k j : Nat} {xs out : List α} (h : TopK s k xs out) (hj : j ≤ k) :
    TopK s j xs (out.take j) := by
  obtain ⟨ys, hp, hs, rfl⟩ := h
  exact ⟨ys, hp, hs, by rw [List.take_take, Nat.min_eq_left hj]⟩

/-- A masked top-k contains `min k (#allowed)` allowed rows, and they are the best allowed rows. -/
theorem mask_filter {floor : Int} {p : α → Bool} {s : α → Int} {k : Nat} {xs out : List α}
    (hf : ∀ a ∈ xs, p a → floor < s a) (h : TopK (maskBy floor p s) k xs out) :
    TopK s k (xs.filter p) (out.filter p) := by
  obtain ⟨ys, hp, hs, rfl⟩ := h
  have hfy : ∀ a ∈ ys, p a → floor < s a := fun a ha => hf a (hp.mem_iff.1 ha)
  have e := allowed_first hfy hs
  refine ⟨ys.filter p, hp.filter p, ?_, ?_⟩
  · refine (hs.sublist List.filter_sublist).imp_of_mem ?_
    intro a b ha hb hab
    simpa [maskBy, (List.mem_filter.1 ha).2, (List.mem_filter.1 hb).2] using hab
  · have e2 : (ys.take k).filter p =
        ((ys.filter p ++ ys.filter fun a => !p a).take k).filter p := by rw [← e]
    rw [e2, List.take_append, List.filter_append]
    have h1 : ((ys.filter p).take k).filter p = (ys.filter p).take k :=
      List.filter_eq_self.2 fun a ha => (List.mem_filter.1 (List.mem_of_mem_take ha)).2
    have h2 : ((ys.filter fun a => !p a).take (k - (ys.filter p).length)).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha hpa
      have := (List.mem_filter.1 (List.mem_of_mem_take ha)).2
      simp [hpa] at this
    rw [h1, h2, List.append_nil]

theorem mask_counts {floor : Int} {p : α → Bool} {s : α → Int} {k : Nat} {xs out : List α}
    (hf : ∀ a ∈ xs, p a → floor < s a) (h : TopK (maskBy floor p s) k xs out) :
    out.countP p = min k (xs.countP p) := by
  simpa [List.countP_eq_length_filter] using (mask_filter hf h).length

/-- An excluded row is selected exactly when fewer than `min k n` rows are allowed. -/
theorem mask_leak_iff {floor : Int} {p : α → Bool} {s : α → Int} {k : Nat} {xs out : List α}
    (hf : ∀ a ∈ xs, p a → floor < s a) (h : TopK (maskBy floor p s) k xs out) :
    (∃ a ∈ out, p a = false) ↔ xs.countP p < min k xs.length := by
  have h1 := h.length
  have h2 := mask_counts hf h
  have h3 := countP_compl p out
  have h4 := List.countP_le_length (p := p) (l := xs)
  have : (∃ a ∈ out, p a = false) ↔ 0 < out.countP fun a => !p a := by
    rw [List.countP_pos_iff]; simp
  rw [this]; omega

/-- If selection returned fewer than `k` allowed rows, it returned every allowed row. -/
theorem mask_exhausts {floor : Int} {p : α → Bool} {s : α → Int} {k : Nat} {xs out : List α}
    (hf : ∀ a ∈ xs, p a → floor < s a) (h : TopK (maskBy floor p s) k xs out)
    (hc : out.countP p < k) : ∀ a ∈ xs, p a → a ∈ out := by
  intro a ha hp
  have h2 := mask_counts hf h
  obtain ⟨rest, hr, -⟩ := h.split
  have h3 := hr.countP_eq p
  rw [List.countP_append] at h3
  have h0 : rest.countP p = 0 := by omega
  rcases List.mem_append.1 (hr.mem_iff.2 ha) with h | h
  · exact h
  · exact absurd hp (by simpa using List.countP_eq_zero.1 h0 a h)
end Masking

/-! ## Table rows, datasets and the engine reply -/

/-- One post-table row as seen by one user. `allowed` is the per-post filter: Bloom or topic. -/
structure Cell where
  row : Nat
  post : Nat
  type : Nat
  score : Int
  allowed : Bool := true
deriving DecidableEq, Repr

/-- `RetrievalDataset.mask_values`: HOME (1) stands for its cold (13), hot (14) and unsplit rows. -/
def maskValues (d : Nat) : List Nat := if d = 1 then [13, 14, 1] else [d]

def eligible (d : Nat) (c : Cell) : Bool := (maskValues d).contains c.type && c.allowed

theorem cold_is_home {c : Cell} (h : eligible 13 c) : eligible 1 c := by
  simp only [eligible, maskValues, Bool.and_eq_true] at h ⊢
  exact ⟨by simp at h ⊢; omega, h.2⟩

/-- `mask_and_top_k` for one dataset. The engine always calls it with `k = large_k`, not with the
request's `top_k`. -/
def Searched (floor : Int) (largeK d : Nat) (table out : List Cell) : Prop :=
  TopK (maskBy floor (eligible d) Cell.score) largeK table out

/-- The executable choice, with the lowest row first among ties, as `jax.lax.top_k` documents. -/
def searchMask (floor : Int) (largeK d : Nat) (table : List Cell) : List Cell :=
  topK (maskBy floor (eligible d) Cell.score) largeK table

/-- `slice_and_top_k`: rank only the rows in `[start, stop)`. -/
def searchSlice (largeK : Nat) (range : Nat × Nat) (table : List Cell) : List Cell :=
  topK Cell.score largeK ((table.take range.2).drop range.1)

/-- `RetrieveRequestBatch::reply` for one user. -/
def serve (largeK topK : Nat) (lists : List (Nat × List Cell)) : List (Nat × Cell) :=
  (lists.flatMap fun d => ((d.2.take largeK).filter fun c => c.post != 0).map (d.1, ·)).take topK

/-- `serve` is `Retrieval.TwoTower.reply` with the table row kept. -/
theorem serve_eq_reply (largeK k : Nat) (lists : List (Nat × List Cell)) :
    (serve largeK k lists).map (fun x => (x.1, TwoTower.Row.mk x.2.post x.2.allowed x.2.score)) =
      TwoTower.reply largeK k
        (lists.map fun d => (d.1, d.2.map fun c => TwoTower.Row.mk c.post c.allowed c.score)) := by
  unfold serve TwoTower.reply
  rw [List.map_take, List.map_flatMap, List.flatMap_map]
  congr 2
  funext d
  rw [← List.map_take, List.filter_map, List.map_map, List.map_map]
  rfl

/-- What every reply satisfies, whatever was launched: entries carry a launched label, name a real
post from that dataset's result, and number at most `top_k`. -/
theorem serve_sound {largeK k : Nat} {lists : List (Nat × List Cell)} :
    (serve largeK k lists).length ≤ k ∧
    ∀ x ∈ serve largeK k lists, x.2.post ≠ 0 ∧ ∃ d ∈ lists, d.1 = x.1 ∧ x.2 ∈ d.2 := by
  refine ⟨by unfold serve; simp; omega, fun x hx => ?_⟩
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hx)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  have := List.mem_filter.1 hc
  exact ⟨by simpa using this.2, d, hd, rfl, List.mem_of_mem_take this.1⟩

/-! ## When the first dataset fills the reply -/

/-- With at least `top_k` allowed HOME rows (or any first dataset), the whole reply is the best
`top_k` of them. No excluded row and no entry from a later dataset appears. -/
theorem first_dataset_fills {floor : Int} {largeK k d : Nat} {table out : List Cell}
    (rest : List (Nat × List Cell)) (hf : ∀ c ∈ table, eligible d c → floor < c.score)
    (hz : ∀ c ∈ table, eligible d c → c.post ≠ 0) (h : Searched floor largeK d table out)
    (hk : k ≤ largeK) (hn : k ≤ table.countP (eligible d)) :
    ∃ best, serve largeK k ((d, out) :: rest) = best.map (d, ·) ∧ best.length = k ∧
      TopK Cell.score k (table.filter (eligible d)) best := by
  have ho : ∀ c ∈ out, c ∈ table := fun c hc => TopK.mem h hc
  have hlen : (out.filter (eligible d)).length = min largeK (table.countP (eligible d)) := by
    simpa [List.countP_eq_length_filter] using mask_counts hf h
  have e := allowed_first (fun c hc => hf c (ho c hc)) (TopK.sorted h)
  have ht : out.take largeK = out := List.take_of_length_le (by
    have := TopK.length h; omega)
  have hE : (out.filter (eligible d)).filter (fun c => c.post != 0) = out.filter (eligible d) := by
    rw [List.filter_eq_self]
    intro c hc
    have := List.mem_filter.1 hc
    simpa using hz c (ho c this.1) this.2
  refine ⟨(out.filter (eligible d)).take k, ?_, by rw [List.length_take]; omega,
    topK_take (mask_filter hf h) hk⟩
  unfold serve
  rw [List.flatMap_cons, ht]
  have e2 : out.filter (fun c => c.post != 0) = out.filter (eligible d) ++
      (out.filter fun c => !eligible d c).filter (fun c => c.post != 0) := by
    conv => lhs; rw [e]
    rw [List.filter_append, hE]
  rw [e2, List.map_append, List.append_assoc, List.take_append_of_le_length (by simp; omega),
    List.map_take]

/-- The same at published sizes: `large_k` 10,000 in the launcher and 1,000 results requested by
home-mixer. -/
theorem default_home_reply {floor : Int} {table out : List Cell} (rest : List (Nat × List Cell))
    (hf : ∀ c ∈ table, eligible 1 c → floor < c.score)
    (hz : ∀ c ∈ table, eligible 1 c → c.post ≠ 0) (h : Searched floor 10000 1 table out)
    (hn : 1000 ≤ table.countP (eligible 1)) :
    (serve 10000 1000 ((1, out) :: rest)).length = 1000 ∧
    ∀ x ∈ serve 10000 1000 ((1, out) :: rest), x.1 = 1 ∧ eligible 1 x.2 := by
  obtain ⟨best, e, hl, hb⟩ := first_dataset_fills rest hf hz h (by decide) hn
  rw [e]
  refine ⟨by simpa using hl, fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, (List.mem_filter.1 (hb.mem hc)).2⟩

/-! ## When an excluded row is returned -/

/-- With one dataset and no padding rows, an excluded post is returned exactly when fewer than
`min top_k n` rows are allowed. The threshold is the request's `top_k`, not `large_k`. -/
theorem excluded_returned_iff {floor : Int} {largeK k d : Nat} {table out : List Cell}
    (hf : ∀ c ∈ table, eligible d c → floor < c.score) (hz : ∀ c ∈ table, c.post ≠ 0)
    (h : Searched floor largeK d table out) (hk : k ≤ largeK) :
    (∃ x ∈ serve largeK k [(d, out)], eligible d x.2 = false) ↔
      table.countP (eligible d) < min k table.length := by
  have e : serve largeK k [(d, out)] = (out.take k).map (d, ·) := by
    unfold serve
    have h1 : out.take largeK = out := List.take_of_length_le (by have := TopK.length h; omega)
    have h2 : out.filter (fun c => c.post != 0) = out :=
      List.filter_eq_self.2 fun c hc => by simpa using hz c (TopK.mem h hc)
    simp [h1, h2, List.map_take]
  rw [e, ← mask_leak_iff hf (topK_take h hk)]
  constructor
  · rintro ⟨x, hx, h0⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact ⟨c, hc, h0⟩
  · rintro ⟨c, hc, h0⟩
    exact ⟨(d, c), List.mem_map_of_mem hc, h0⟩

/-- If every row outside the dataset is padding, `reply` removes all of them. A table holding only
HOME rows therefore never returns an excluded row for HOME. -/
theorem padding_never_returned {floor : Int} {largeK k d : Nat} {table out : List Cell}
    (hp : ∀ c ∈ table, c.post ≠ 0 → eligible d c) (h : Searched floor largeK d table out) :
    ∀ x ∈ serve largeK k [(d, out)], eligible d x.2 := by
  intro x hx
  obtain ⟨h0, d', hd, -, hm⟩ := serve_sound.2 x hx
  obtain rfl := List.mem_singleton.1 hd
  exact hp _ (TopK.mem h hm) h0

/-- A small instance: one post on the requested topic, three off it, `top_k = 3`. Two off-topic
posts are returned. -/
theorem topic_shortage_example :
    let table : List Cell := [⟨0, 21, 1, 9, false⟩, ⟨1, 22, 1, 4, true⟩, ⟨2, 23, 1, 8, false⟩,
      ⟨3, 24, 1, 7, false⟩]
    let out : List Cell := [⟨1, 22, 1, 4, true⟩, ⟨0, 21, 1, 9, false⟩, ⟨2, 23, 1, 8, false⟩,
      ⟨3, 24, 1, 7, false⟩]
    Searched (-1000) 10000 1 table out ∧
    (serve 10000 3 [(1, out)]).map (fun x => (x.2.post, x.2.allowed)) =
      [(22, true), (21, false), (23, false)] := by
  intro table out
  exact ⟨⟨out, by decide, by decide, rfl⟩, by decide⟩

/-! ## The separate cold-start list

`_serving_target_dataset_types` appends HOME_COLD (13) after the launched datasets when the table
holds cold rows, so a HOME launch searches `(HOME, HOME_COLD)`. -/

/-- What both search paths guarantee about a dataset's result. -/
structure Covers (largeK d : Nat) (table out : List Cell) : Prop where
  sub : ∀ c ∈ out, c ∈ table
  size : out.length ≤ largeK
  all : out.countP (eligible d) < largeK → ∀ c ∈ table, eligible d c → c ∈ out

theorem searched_covers {floor : Int} {largeK d : Nat} {table out : List Cell}
    (hf : ∀ c ∈ table, eligible d c → floor < c.score) (h : Searched floor largeK d table out) :
    Covers largeK d table out :=
  ⟨fun _ hc => TopK.mem h hc, by have := TopK.length h; omega, mask_exhausts hf h⟩

theorem slice_covers {largeK d : Nat} {table out : List Cell}
    (h : TopK Cell.score largeK (table.filter (eligible d)) out) : Covers largeK d table out := by
  have he : ∀ c ∈ out, eligible d c := fun c hc => (List.mem_filter.1 (h.mem hc)).2
  refine ⟨fun c hc => (List.mem_filter.1 (h.mem hc)).1, by have := h.length; omega, ?_⟩
  intro hn c hc hp
  rw [List.countP_eq_length.2 he] at hn
  obtain ⟨rest, hr, -⟩ := h.split
  have h1 := h.length
  have h2 := hr.length_eq
  have : rest = [] := by
    apply List.eq_nil_of_length_eq_zero; simp only [List.length_append] at h2; omega
  subst this
  simpa using hr.mem_iff.2 (List.mem_filter.2 ⟨hc, hp⟩)

/-- The HOME part of a reply that also has a cold list. -/
def homePart (largeK : Nat) (home : List Cell) : List (Nat × Cell) :=
  ((home.take largeK).filter fun c => c.post != 0).map (1, ·)

theorem serve_home_cold (largeK k : Nat) (home cold : List Cell) :
    serve largeK k [(1, home), (13, cold)] = (homePart largeK home).take k ++
      ((((cold.take largeK).filter fun c => c.post != 0).map (13, ·)).take
        (k - (homePart largeK home).length)) := by
  simp [serve, homePart, List.take_append]

/-- A cold entry is reached only if HOME supplied fewer than `top_k` real posts. In that case HOME
already returned every one of its allowed rows, so the same table row is in the reply twice. -/
theorem cold_entry_is_repeat {largeK k : Nat} {table home cold : List Cell}
    (hz : ∀ c ∈ table, eligible 1 c → c.post ≠ 0) (hh : Covers largeK 1 table home)
    (hk : k ≤ largeK) {c : Cell} (hc : (13, c) ∈ serve largeK k [(1, home), (13, cold)])
    (ht : c ∈ table) (he : eligible 1 c) :
    (homePart largeK home).length < k ∧ (1, c) ∈ serve largeK k [(1, home), (13, cold)] := by
  rw [serve_home_cold] at hc ⊢
  have hnot : ∀ {l : List (Nat × Cell)}, (∀ x ∈ l, x.1 = 1) → (13, c) ∉ l := by
    intro l h hm; have := h _ hm; simp at this
  have hl : (homePart largeK home).length < k := by
    rcases List.mem_append.1 hc with h | h
    · exact absurd (List.mem_of_mem_take h) (hnot (by
        intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl))
    · have := List.length_pos_of_mem h
      simp only [List.length_take] at this; omega
  refine ⟨hl, List.mem_append_left _ ?_⟩
  rw [List.take_of_length_le (Nat.le_of_lt hl)]
  have ht' : home.take largeK = home := List.take_of_length_le hh.size
  have hsmall : home.countP (eligible 1) < largeK := by
    have h1 : home.countP (eligible 1) ≤ (homePart largeK home).length := by
      simp only [homePart, ht', List.length_map, ← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro x hx hp; simpa using hz x (hh.sub x hx) hp
    omega
  refine List.mem_map.2 ⟨c, List.mem_filter.2 ⟨?_, by simpa using hz c ht he⟩, rfl⟩
  rw [ht']; exact hh.all hsmall c ht he

/-- Entries whose key was already seen do not change a keep-first pass. -/
theorem dedup_absorbs {α κ : Type} [DecidableEq κ] (key : α → κ) (xs ys zs : List α)
    (seen : List κ) (h : ∀ y ∈ ys, key y ∈ seen ∨ ∃ x ∈ xs, key x = key y) :
    dedupBy key seen (xs ++ ys ++ zs) = dedupBy key seen (xs ++ zs) := by
  induction xs generalizing seen with
  | nil =>
    simp only [List.nil_append]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have h1 : key y ∈ seen := by simpa using h y (by simp)
      rw [List.cons_append, dedupBy, ite_eq_left h1]
      exact ih fun z hz => h z (by simp [hz])
  | cons x xs ih =>
    simp only [List.cons_append, dedupBy]
    split
    · rename_i hx
      apply ih
      intro y hy
      rcases h y hy with h | ⟨z, hz, e⟩
      · exact .inl h
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact .inl (e ▸ hx)
        · exact .inr ⟨z, hz, e⟩
    · congr 1
      apply ih
      intro y hy
      rcases h y hy with h | ⟨z, hz, e⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact .inl (by simp [e])
        · exact .inr ⟨z, hz, e⟩

/-- The extra cold list never adds or removes a candidate. Home-mixer joins sources in order and
its first filter keeps the first entry per post, so the surviving entries are the same as without
the cold list, whatever other sources return. `hc` holds on the fast path, and on the mask path
when the table has only HOME and padding rows. -/
theorem cold_list_changes_no_candidate {largeK k : Nat} {table home cold : List Cell}
    (hz : ∀ c ∈ table, eligible 1 c → c.post ≠ 0) (hh : Covers largeK 1 table home)
    (hk : k ≤ largeK) (hc : ∀ c ∈ cold, c.post ≠ 0 → c ∈ table ∧ eligible 1 c)
    (before after : List (Nat × Cell)) :
    dedupBy (·.2.post) [] (before ++ serve largeK k [(1, home), (13, cold)] ++ after) =
      dedupBy (·.2.post) [] (before ++ serve largeK k [(1, home)] ++ after) := by
  have e1 : serve largeK k [(1, home)] = (homePart largeK home).take k := by
    simp [serve, homePart]
  rw [serve_home_cold, e1, ← List.append_assoc before]
  apply dedup_absorbs
  intro y hy
  have hy' : y ∈ serve largeK k [(1, home), (13, cold)] := by
    rw [serve_home_cold]; exact List.mem_append_right _ hy
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hy)
  have hcm := List.mem_filter.1 hcm
  obtain ⟨ht, he⟩ := hc c (List.mem_of_mem_take hcm.1) (by simpa using hcm.2)
  have hr := cold_entry_is_repeat hz hh hk hy' ht he
  rw [serve_home_cold] at hr
  refine .inr ⟨(1, c), List.mem_append_right _ ?_, rfl⟩
  rcases List.mem_append.1 hr.2 with h | h
  · exact h
  · obtain ⟨_, _, e⟩ := List.mem_map.1 (List.mem_of_mem_take h)
    have := congrArg Prod.fst e; simp at this

/-- The mask-path case in full: in a table of HOME and padding rows, searching `(HOME, HOME_COLD)`
gives the same candidates as searching HOME alone, for every tie order, corpus size and `top_k` up
to `large_k`. -/
theorem home_table_cold_is_noop {floor : Int} {largeK k : Nat} {table home cold : List Cell}
    (ht : ∀ c ∈ table, c.post ≠ 0 ↔ eligible 1 c)
    (hf : ∀ c ∈ table, eligible 1 c → floor < c.score) (hh : Searched floor largeK 1 table home)
    (hc : Searched floor largeK 13 table cold) (hk : k ≤ largeK) (before after : List (Nat × Cell)) :
    dedupBy (·.2.post) [] (before ++ serve largeK k [(1, home), (13, cold)] ++ after) =
      dedupBy (·.2.post) [] (before ++ serve largeK k [(1, home)] ++ after) :=
  cold_list_changes_no_candidate (fun c h => (ht c h).2) (searched_covers hf hh) hk
    (fun c h h0 => ⟨TopK.mem hc h, (ht c (TopK.mem hc h)).1 h0⟩) before after

/-- So after that filter no Phoenix candidate keeps the cold label as its served type. -/
theorem cold_label_never_survives {largeK k : Nat} {table home cold : List Cell}
    (hz : ∀ c ∈ table, eligible 1 c → c.post ≠ 0) (hh : Covers largeK 1 table home)
    (hk : k ≤ largeK) (hc : ∀ c ∈ cold, c.post ≠ 0 → c ∈ table ∧ eligible 1 c) :
    ∀ x ∈ dedupBy (·.2.post) [] (serve largeK k [(1, home), (13, cold)]), x.1 = 1 := by
  have e := cold_list_changes_no_candidate hz hh hk hc [] []
  simp only [List.nil_append, List.append_nil] at e
  rw [e]
  intro x hx
  obtain ⟨-, d, hd, h1, -⟩ := serve_sound.2 x ((dedupBy_sublist _ _ _).subset hx)
  obtain rfl := List.mem_singleton.1 hd
  exact h1.symm

/-- The repeat does happen in a two-post corpus with `top_k = 5`. The hot post 12 even appears under
the cold label, because the cold search ran out of cold rows. Keep-first removes both repeats. -/
theorem cold_repeat_example :
    let table : List Cell := [⟨0, 11, 13, 5, true⟩, ⟨1, 12, 14, 9, true⟩, ⟨2, 0, 0, 7, true⟩]
    let home : List Cell := [⟨1, 12, 14, 9, true⟩, ⟨0, 11, 13, 5, true⟩, ⟨2, 0, 0, 7, true⟩]
    let cold : List Cell := [⟨0, 11, 13, 5, true⟩, ⟨1, 12, 14, 9, true⟩, ⟨2, 0, 0, 7, true⟩]
    Searched (-1000) 10000 1 table home ∧ Searched (-1000) 10000 13 table cold ∧
    (serve 10000 5 [(1, home), (13, cold)]).map (fun x => (x.1, x.2.post)) =
      [(1, 12), (1, 11), (13, 11), (13, 12)] ∧
    (dedupBy (·.2.post) [] (serve 10000 5 [(1, home), (13, cold)])).map (fun x => (x.1, x.2.post)) =
      [(1, 12), (1, 11)] := by
  intro table home cold
  exact ⟨⟨home, by decide, by decide, rfl⟩, ⟨cold, by decide, by decide, rfl⟩, by decide, by decide⟩

/-! ## Dataset ranges and the fast path -/

abbrev Ranges := List (Nat × Nat × Nat)

/-- `ranges.get(v)`. -/
def range? (rs : Ranges) (v : Nat) : Option (Nat × Nat) := (rs.find? fun r => r.1 == v).map (·.2)

/-- `RetrievalDataset.home_union_range`. -/
def homeUnion (rs : Ranges) : Option (Nat × Nat) :=
  match range? rs 13, range? rs 14 with
  | some c, some h => if c.2 = h.1 then some (c.1, h.2) else range? rs 1
  | c, h => (range? rs 1).or (c.or h)

/-- `_finalize_serving_ranges`: age-trim the cold range, then set HOME to the untrimmed union. -/
def finalize (trimmed : Nat × Nat → Nat × Nat) (rs : Ranges) : Ranges :=
  let cut := rs.map fun r => if r.1 = 13 then (13, trimmed r.2) else r
  match homeUnion rs with
  | none => cut
  | some u => (1, u) :: cut.filter fun r => r.1 != 1

/-- `_serving_target_dataset_types`. -/
def targets (topicFilter : Bool) (launch : List Nat) (rs : Ranges) : List Nat :=
  if rs = [] ∨ topicFilter then launch
  else if 1 ∈ launch ∧ (range? rs 13).isSome ∧ 13 ∉ launch then launch ++ [13] else launch

/-- `_get_dataset_ranges`: the fast path runs only if switched on, with no per-post filter and a
range for every target. -/
def fastRanges (slice bloom topic : Bool) (rs : Ranges) (ts : List Nat) : Option (List (Nat × Nat)) :=
  if !slice || bloom || topic || rs.isEmpty then none else ts.mapM (range? rs)

theorem range?_mem {rs : Ranges} {v : Nat} {r : Nat × Nat} (h : range? rs v = some r) :
    (v, r.1, r.2) ∈ rs := by
  unfold range? at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.find?_some hx
  have h2 := List.mem_of_find?_eq_some hx
  have : x.1 = v := by simpa using h1
  subst this; exact h2

theorem runs_nonempty (types : List Nat) : ∀ (i : Nat), ∀ r ∈ TwoTower.runs i types, r.2.1 < r.2.2 := by
  induction types with
  | nil => simp [TwoTower.runs]
  | cons a as ih =>
    intro i r hr
    rw [TwoTower.runs.eq_2] at hr
    have h0 := ih (i + 1)
    have hst := TwoTower.runs_start (i + 1) as
    split at hr
    · simp at hr; subst hr; simp
    · rename_i h1
      rw [h1] at h0 hst
      have hst := by simpa using hst
      split at hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · have := h0 _ List.mem_cons_self; simp at this ⊢; omega
        · exact h0 r (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.1 hr with rfl | hr
        · simp
        · exact h0 r hr

theorem ranges_runs {types : List Nat} {rs : Ranges} (h : TwoTower.datasetRanges types = some rs) :
    rs = TwoTower.runs 0 types := by
  unfold TwoTower.datasetRanges at h
  simp only at h
  split at h
  · simp at h
  · exact (Option.some.inj h).symm

theorem range?_none {types : List Nat} {rs : Ranges} (h : TwoTower.datasetRanges types = some rs)
    {v : Nat} (hv : range? rs v = none) (j : Nat) : types[j]? ≠ some v := by
  intro hj
  obtain ⟨r, hr, e, -⟩ := (TwoTower.runs_spec types 0 j v).2 ⟨Nat.zero_le _, by simpa using hj⟩
  rw [← ranges_runs h] at hr
  simp only [range?, Option.map_eq_none_iff, List.find?_eq_none] at hv
  exact hv r hr (by simp [e])

/-- The HOME range is exactly the rows of the HOME mask, provided the table does not store unsplit
HOME rows next to cold or hot ones. -/
theorem homeUnion_exact {types : List Nat} {rs : Ranges}
    (h : TwoTower.datasetRanges types = some rs) {u : Nat × Nat} (hu : homeUnion rs = some u)
    (hm : range? rs 1 = none ∨ (range? rs 13 = none ∧ range? rs 14 = none)) (j : Nat) :
    (u.1 ≤ j ∧ j < u.2) ↔ ∃ v, types[j]? = some v ∧ v ∈ maskValues 1 := by
  have ex : ∀ {v : Nat} {r : Nat × Nat}, range? rs v = some r →
      ((r.1 ≤ j ∧ j < r.2) ↔ types[j]? = some v) :=
    fun hr => TwoTower.datasetRanges_exact h (range?_mem hr) j
  have ne : ∀ {v : Nat} {r : Nat × Nat}, range? rs v = some r → r.1 < r.2 := by
    intro v r hr
    have := range?_mem hr
    rw [ranges_runs h] at this
    exact runs_nonempty types 0 _ this
  have no : ∀ {v : Nat}, range? rs v = none → types[j]? ≠ some v := fun hv => range?_none h hv j
  have goal : (∃ v, types[j]? = some v ∧ v ∈ maskValues 1) ↔
      types[j]? = some 13 ∨ types[j]? = some 14 ∨ types[j]? = some 1 := by
    simp [maskValues]
    constructor
    · rintro ⟨v, h1, rfl | rfl | rfl⟩ <;> simp [h1]
    · rintro (h | h | h)
      · exact ⟨13, h, by simp⟩
      · exact ⟨14, h, by simp⟩
      · exact ⟨1, h, by simp⟩
  rw [goal]
  unfold homeUnion at hu
  rcases h13 : range? rs 13 with _ | c <;> rcases h14 : range? rs 14 with _ | t <;>
    rw [h13, h14] at hu <;> simp only at hu
  · have := ex (by simpa using hu : range? rs 1 = some u)
    simp [this, no h13, no h14]
  · have h1 : range? rs 1 = none := by simpa [h14] using hm
    rw [h1] at hu
    have : t = u := by simpa using hu
    subst this; simp [ex h14, no h13, no h1]
  · have h1 : range? rs 1 = none := by simpa [h13] using hm
    rw [h1] at hu
    have : c = u := by simpa using hu
    subst this; simp [ex h13, no h14, no h1]
  · have h1 : range? rs 1 = none := by simpa [h13] using hm
    split at hu
    · rename_i he
      have : (c.1, t.2) = u := by simpa using hu
      subst this
      have a := ex h13; have b := ex h14
      have p := ne h13; have q := ne h14
      simp only [no h1, or_false]
      rw [← a, ← b]; omega
    · rw [h1] at hu; simp at hu

/-- Without that proviso the paths differ: with unsplit HOME rows stored beside a cold slice, the
fast path's HOME range skips the cold rows that the mask path searches. -/
theorem fast_home_can_differ :
    homeUnion [(1, 0, 2), (13, 2, 3)] = some (0, 2) ∧ (13 ∈ maskValues 1) := by decide

/-- The age trim changes only the cold range. HOME keeps the untrimmed cold rows. -/
theorem trim_keeps_home (trimmed : Nat × Nat → Nat × Nat) {rs : Ranges} {u : Nat × Nat}
    (h : homeUnion rs = some u) : range? (finalize trimmed rs) 1 = some u := by
  simp [finalize, h, range?]

/-- A slice whose bounds match a predicate row by row is the filtered table. -/
theorem slice_is_filter {α : Type} (p : α → Bool) (xs : List α) :
    ∀ (s e : Nat), (∀ (j : Nat) (hj : j < xs.length), (s ≤ j ∧ j < e) ↔ p xs[j]) →
      (xs.take e).drop s = xs.filter p := by
  induction xs with
  | nil => intro s e _; simp
  | cons x xs ih =>
    intro s e h
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have tail : ∀ (j : Nat) (hj : j < xs.length), (s - 1 ≤ j ∧ j < e - 1) ↔ p xs[j] := by
      intro j hj
      have h1 := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h1
      rw [← h1]
      constructor
      · intro h; omega
      · intro h; omega
    have ih := ih (s - 1) (e - 1) tail
    cases e with
    | zero =>
      have hp : ¬p x := by rw [← h0]; omega
      simp only [List.take_zero, List.drop_nil]
      rw [List.filter_cons_of_neg hp, ← ih]; simp
    | succ e =>
      cases s with
      | zero =>
        have hp : p x := by rw [← h0]; omega
        rw [List.filter_cons_of_pos hp, ← ih]; simp
      | succ s =>
        have hp : ¬p x := by rw [← h0]; omega
        rw [List.filter_cons_of_neg hp, ← ih]; simp

/-- The fast path returns the best allowed rows and nothing else, and the scores it returns are
those of the allowed rows the mask path returns. -/
theorem fast_path_agrees {floor : Int} {largeK d s e : Nat} {table fast slow : List Cell}
    (hr : ∀ (j : Nat) (hj : j < table.length), (s ≤ j ∧ j < e) ↔ eligible d table[j])
    (hf : ∀ c ∈ table, eligible d c → floor < c.score)
    (h : TopK Cell.score largeK ((table.take e).drop s) fast) (hs : Searched floor largeK d table slow) :
    (∀ c ∈ fast, eligible d c) ∧ fast.map Cell.score = (slow.filter (eligible d)).map Cell.score := by
  rw [slice_is_filter _ _ _ _ hr] at h
  exact ⟨fun c hc => (List.mem_filter.1 (h.mem hc)).2, h.scores_unique (mask_filter hf hs)⟩

/-! ## Fixed-capacity windows and the sharded search (`strided_dataset_top_k`) -/

/-- Shard `i` of `S` holds logical row `r * S + i` in local row `r`. The window of width
`min(ceil(capacity / S), rows)` starting at `min(start, rows - width)` contains every local row of
the dataset, and nothing outside the shard is read. -/
theorem window_covers {S i rows lo hi cap : Nat} (hi' : i < S) (hc : hi - lo ≤ cap)
    (hr : hi ≤ rows * S) :
    let width := min ((cap + S - 1) / S) rows
    let start := min (TwoTower.shardBound lo i S) (rows - width)
    start + width ≤ rows ∧ ∀ r, lo ≤ r * S + i → r * S + i < hi → start ≤ r ∧ r < start + width := by
  intro width start
  have h1 := TwoTower.shard_width hi' hc
  have h2 : TwoTower.shardBound hi i S ≤ rows := by
    unfold TwoTower.shardBound
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
  refine ⟨by omega, fun r a b => ?_⟩
  have := (TwoTower.shard_window hi' lo hi r).2 ⟨a, b⟩
  omega

/-- A logical row number with its score. -/
abbrev Scored := Nat × Int

def inRange (lo hi : Nat) (x : Scored) : Bool := decide (lo ≤ x.1 ∧ x.1 < hi)

/-- The rows of one shard, and the part its window reads. -/
def shardRows (score : Nat → Int) (S rows i : Nat) : List Scored :=
  (List.range rows).map fun r => (r * S + i, score (r * S + i))
def shardWindow (score : Nat → Int) (S rows lo cap i : Nat) : List Scored :=
  let width := min ((cap + S - 1) / S) rows
  let start := min (TwoTower.shardBound lo i S) (rows - width)
  ((shardRows score S rows i).drop start).take width

theorem window_filter (score : Nat → Int) {S rows lo hi cap i : Nat} (hi' : i < S)
    (hc : hi - lo ≤ cap) (hr : hi ≤ rows * S) :
    (shardWindow score S rows lo cap i).filter (inRange lo hi) =
      (shardRows score S rows i).filter (inRange lo hi) := by
  obtain ⟨h1, h2⟩ := window_covers hi' hc hr
  simp only [shardWindow]
  generalize min ((cap + S - 1) / S) rows = w at *
  generalize min (TwoTower.shardBound lo i S) (rows - w) = a at *
  have hget : ∀ {l : List Scored}, (∀ x ∈ l, inRange lo hi x = false) → l.filter (inRange lo hi) = [] := by
    intro l h; rw [List.filter_eq_nil_iff]; intro x hx; simp [h x hx]
  have e : shardRows score S rows i = (shardRows score S rows i).take a ++
      ((shardRows score S rows i).drop a).take w ++ ((shardRows score S rows i).drop a).drop w := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  conv => rhs; rw [e]
  rw [List.filter_append, List.filter_append]
  rw [hget (l := (shardRows score S rows i).take a), hget (l := ((shardRows score S rows i).drop a).drop w)]
  · simp
  · intro x hx
    rw [List.drop_drop] at hx
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    simp only [inRange, shardRows, List.getElem_drop, List.getElem_map, List.getElem_range,
      decide_eq_false_iff_not]
    intro ⟨p, q⟩
    have := h2 _ p q; omega
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hn
    simp only [inRange, shardRows, List.getElem_take, List.getElem_map, List.getElem_range,
      decide_eq_false_iff_not]
    intro ⟨p, q⟩
    have := h2 _ p q; omega

/-- Per-shard top-`k`, gather, then a top-`m` with `m ≤ k`: the same as one top-`m` over all rows.
The source merges with `m = min(top_k, capacity)`. -/
theorem sharded_topK {α : Type} {s : α → Int} {k m : Nat} (hm : m ≤ k)
    (shards : List (List α × List α)) {out : List α}
    (hs : ∀ p ∈ shards, TopK s k p.1 p.2) (h : TopK s m (shards.flatMap (·.2)) out) :
    TopK s m (shards.flatMap (·.1)) out := by
  obtain ⟨ys, hp, ho, rfl⟩ := h
  have := topK_take (topK_of_shards shards hs ⟨ys, hp, ho, rfl⟩) hm
  rwa [List.take_take, Nat.min_eq_left hm] at this

/-- The sharded search is exact: the in-range rows it returns are the best in-range rows of the
whole table. -/
theorem strided_search {floor : Int} {score : Nat → Int} {S rows lo hi cap k m : Nat}
    (hc : hi - lo ≤ cap) (hr : hi ≤ rows * S) (hm : m ≤ k) (hf : ∀ g, floor < score g)
    (picked : Nat → List Scored) {out : List Scored}
    (hs : ∀ i, i < S → TopK (maskBy floor (inRange lo hi) (·.2)) k
      (shardWindow score S rows lo cap i) (picked i))
    (h : TopK (maskBy floor (inRange lo hi) (·.2)) m ((List.range S).flatMap picked) out) :
    TopK (·.2) m (((List.range S).flatMap (shardRows score S rows)).filter (inRange lo hi))
      (out.filter (inRange lo hi)) := by
  have h1 := sharded_topK hm ((List.range S).map fun i => (shardWindow score S rows lo cap i, picked i))
    (by
      intro p hp
      obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hp
      exact hs i (List.mem_range.1 hi'))
    (out := out) (by simpa [List.flatMap_map] using h)
  have hpos : ∀ x ∈ ((List.range S).map fun i =>
      (shardWindow score S rows lo cap i, picked i)).flatMap (·.1), inRange lo hi x → floor < x.2 := by
    intro x hx _
    simp only [List.flatMap_map, List.mem_flatMap] at hx
    obtain ⟨i, -, hx⟩ := hx
    unfold shardWindow at hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    exact hf _
  have h2 := mask_filter hpos h1
  have e : (((List.range S).map fun i => (shardWindow score S rows lo cap i, picked i)).flatMap
      (·.1)).filter (inRange lo hi) =
      ((List.range S).flatMap (shardRows score S rows)).filter (inRange lo hi) := by
    simp only [List.flatMap_map, List.filter_flatMap]
    have : ∀ l : List Nat, (∀ i ∈ l, i < S) →
        l.flatMap (fun i => (shardWindow score S rows lo cap i).filter (inRange lo hi)) =
        l.flatMap (fun i => (shardRows score S rows i).filter (inRange lo hi)) := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        intro hl
        rw [List.flatMap_cons, List.flatMap_cons, window_filter score (hl i (by simp)) hc hr,
          ih fun j hj => hl j (by simp [hj])]
    exact this _ fun i hi' => List.mem_range.1 hi'
  rwa [e] at h2

/-! ## An unordered selection kernel

The radix-select kernel documents unordered output. `reply` cuts each list by position, so it needs
the order. No published code turns that kernel on. -/

/-- With `top_k` below the number of rows, an unordered list can lose the best row. -/
theorem unordered_cut_loses_best :
    ∃ selected : List Cell, ∃ table : List Cell,
      (∃ t, TopK Cell.score 2 table t ∧ selected.Perm t) ∧
      (∃ best ∈ table, (∀ c ∈ table, c.score ≤ best.score) ∧
        ∀ x ∈ serve 2 1 [(1, selected)], x.2.score < best.score) := by
  refine ⟨[⟨1, 12, 1, 1, true⟩, ⟨0, 11, 1, 9, true⟩], [⟨0, 11, 1, 9, true⟩, ⟨1, 12, 1, 1, true⟩],
    ⟨[⟨0, 11, 1, 9, true⟩, ⟨1, 12, 1, 1, true⟩], ⟨_, .refl _, by decide, rfl⟩, List.Perm.swap ..⟩,
    ⟨0, 11, 1, 9, true⟩, by decide, by decide, by decide⟩

/-! ## Score arithmetic: int8 tables, slots and the mixture head -/
section Arithmetic

/-- `|x - y| ≤ e`, without an absolute value. -/
def Near (x y e : Rat) : Prop := x - y ≤ e ∧ y - x ≤ e

theorem Near.add {a b c d e f : Rat} (h : Near a b e) (h' : Near c d f) :
    Near (a + c) (b + d) (e + f) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; constructor <;> grind

theorem mul_bound {x y X Y : Rat} (hx : -X ≤ x ∧ x ≤ X) (hy : -Y ≤ y ∧ y ≤ Y) :
    -(X * Y) ≤ x * y ∧ x * y ≤ X * Y := by
  have h1 := Rat.mul_nonneg (a := X - x) (b := Y + y) (by grind) (by grind)
  have h2 := Rat.mul_nonneg (a := X + x) (b := Y - y) (by grind) (by grind)
  have h3 := Rat.mul_nonneg (a := X - x) (b := Y - y) (by grind) (by grind)
  have h4 := Rat.mul_nonneg (a := X + x) (b := Y + y) (by grind) (by grind)
  constructor <;> grind

/-- `jnp.round`: to nearest, ties to even. -/
def roundEven (x : Rat) : Int :=
  let f := x.floor
  let r := x - f
  if r < 1 / 2 then f else if 1 / 2 < r then f + 1 else if f % 2 = 0 then f else f + 1

theorem roundEven_near (x : Rat) : Near (roundEven x) x (1 / 2) := by
  have h1 : (x.floor : Rat) ≤ x := Rat.floor_le x
  have h2 : x < (x.floor : Rat) + 1 := by
    have := Rat.lt_floor_add_one x; simpa using this
  unfold roundEven Near
  simp only
  split
  · constructor <;> grind
  · split
    · rw [Rat.intCast_add]; constructor <;> grind
    · split
      · constructor <;> grind
      · rw [Rat.intCast_add]; constructor <;> grind

/-- `jnp.clip(jnp.round(x / s), -127, 127)`. -/
def quant (s x : Rat) : Int := max (-127) (min 127 (roundEven (x / s)))

theorem quant_range (s x : Rat) : -127 ≤ quant s x ∧ quant s x ≤ 127 := by unfold quant; omega

/-- With the row scale at least `max|x| / 127`, one quantized entry is off by at most half a step. -/
theorem quant_near {s x : Rat} (hs : 0 < s) (hx : -(127 * s) ≤ x ∧ x ≤ 127 * s) :
    Near (quant s x * s) x (s / 2) := by
  have hq : x / s * s = x := Rat.div_mul_cancel (by grind)
  have lo : -127 ≤ x / s := by
    rw [← Rat.not_lt]; intro h
    have := Rat.mul_lt_mul_of_pos_right h hs; grind
  have hi : x / s ≤ 127 := by
    rw [← Rat.not_lt]; intro h
    have := Rat.mul_lt_mul_of_pos_right h hs; grind
  have hr := roundEven_near (x / s)
  have key : quant s x = roundEven (x / s) := by
    have a : (-128 : Rat) < roundEven (x / s) := by have := hr.2; grind
    have b : (roundEven (x / s) : Rat) < 128 := by have := hr.1; grind
    have a' : (-128 : Int) < roundEven (x / s) := by
      rw [← Rat.intCast_lt_intCast]; simpa using a
    have b' : roundEven (x / s) < (128 : Int) := by
      rw [← Rat.intCast_lt_intCast]; simpa using b
    unfold quant; omega
  rw [key]
  have h1 := Rat.mul_nonneg (a := 1 / 2 - (roundEven (x / s) - x / s)) (b := s)
    (by have := hr.1; grind) (by grind)
  have h2 := Rat.mul_nonneg (a := 1 / 2 - (x / s - roundEven (x / s))) (b := s)
    (by have := hr.2; grind) (by grind)
  constructor <;> grind

/-- `sum u * p` over one user/post pair of vectors. -/
def dot : List (Rat × Rat) → Rat
  | [] => 0
  | x :: xs => x.1 * x.2 + dot xs

/-- The int32 accumulator of `int8_dot_padded`. -/
def acc (us ps : Rat) : List (Rat × Rat) → Int
  | [] => 0
  | x :: xs => quant us x.1 * quant ps x.2 + acc us ps xs

/-- The int8 score: `acc * user_scale * post_scale`. -/
def int8Score (us ps : Rat) (v : List (Rat × Rat)) : Rat := acc us ps v * us * ps

theorem acc_bound (us ps : Rat) (v : List (Rat × Rat)) :
    -(16129 * (v.length : Int)) ≤ acc us ps v ∧ acc us ps v ≤ 16129 * v.length := by
  induction v with
  | nil => simp [acc]
  | cons x xs ih =>
    have a := quant_range us x.1
    have b := quant_range ps x.2
    have h1 : quant us x.1 * quant ps x.2 ≤ 16129 := by
      have p := Int.mul_nonneg (a := 127 - quant us x.1) (b := 127 + quant ps x.2) (by omega) (by omega)
      have q := Int.mul_nonneg (a := 127 + quant us x.1) (b := 127 - quant ps x.2) (by omega) (by omega)
      grind
    have h2 : -16129 ≤ quant us x.1 * quant ps x.2 := by
      have p := Int.mul_nonneg (a := 127 - quant us x.1) (b := 127 - quant ps x.2) (by omega) (by omega)
      have q := Int.mul_nonneg (a := 127 + quant us x.1) (b := 127 + quant ps x.2) (by omega) (by omega)
      grind
    simp only [acc, List.length_cons]; omega

/-- The accumulator cannot overflow int32 at any width up to 133,000. -/
theorem acc_fits_int32 (us ps : Rat) {v : List (Rat × Rat)} (h : v.length ≤ 133000) :
    -2 ^ 31 < acc us ps v ∧ acc us ps v < 2 ^ 31 := by
  have := acc_bound us ps v; omega

/-- Int8 scoring is within `127 * n * user_scale * post_scale` of the exact dot product. With scales
`max|u| / 127` and `max|p| / 127` that is `n * max|u| * max|p| / 127`. -/
theorem int8_error {us ps : Rat} (hu : 0 < us) (hp : 0 < ps) (v : List (Rat × Rat))
    (hv : ∀ x ∈ v, (-(127 * us) ≤ x.1 ∧ x.1 ≤ 127 * us) ∧ (-(127 * ps) ≤ x.2 ∧ x.2 ≤ 127 * ps)) :
    Near (int8Score us ps v) (dot v) (v.length * (127 * us * ps)) := by
  induction v with
  | nil => simp [int8Score, acc, dot, Near] <;> grind
  | cons x xs ih =>
    have ih := ih fun y hy => hv y (by simp [hy])
    obtain ⟨bu, bp⟩ := hv x (by simp)
    have qu := quant_near hu bu
    have qp := quant_near hp bp
    have rq := quant_range ps x.2
    have rq1 : (-127 : Rat) ≤ quant ps x.2 := by
      have := Rat.intCast_le_intCast.2 rq.1; simpa using this
    have rq2 : (quant ps x.2 : Rat) ≤ 127 := by
      have := Rat.intCast_le_intCast.2 rq.2; simpa using this
    -- the post entry after quantization is still within 127 steps
    have bq : -(127 * ps) ≤ quant ps x.2 * ps ∧ quant ps x.2 * ps ≤ 127 * ps := by
      have a := Rat.mul_nonneg (a := 127 - quant ps x.2) (b := ps) (by grind) (by grind)
      have b := Rat.mul_nonneg (a := 127 + quant ps x.2) (b := ps) (by grind) (by grind)
      constructor <;> grind
    have t1 := mul_bound (x := x.1) (y := quant ps x.2 * ps - x.2) (X := 127 * us) (Y := ps / 2) bu
      ⟨by have := qp.2; grind, qp.1⟩
    have t2 := mul_bound (x := quant us x.1 * us - x.1) (y := quant ps x.2 * ps) (X := us / 2)
      (Y := 127 * ps) ⟨by have := qu.2; grind, qu.1⟩ bq
    have term : Near ((quant us x.1 : Rat) * quant ps x.2 * us * ps) (x.1 * x.2) (127 * us * ps) := by
      constructor <;> grind
    have := term.add ih
    simp only [int8Score, acc, dot, List.length_cons, Rat.intCast_add, Rat.intCast_mul,
      Rat.natCast_add] at this ⊢
    have e1 : ((quant us x.1 : Rat) * quant ps x.2 + acc us ps xs) * us * ps =
        quant us x.1 * quant ps x.2 * us * ps + acc us ps xs * us * ps := by grind
    have e2 : ((xs.length : Rat) + (1 : Nat)) * (127 * us * ps) =
        127 * us * ps + xs.length * (127 * us * ps) := by grind
    rw [e1, e2]; exact this

/-- Selecting by a computed score that is within `e` of the true score returns near-best rows: no
row left out beats a returned row by more than `2 * e`. `s` is the rank of the computed score, so
rounding that preserves order is included in `q`. -/
theorem approximate_topK {α : Type} {s : α → Int} {q t : α → Rat} {e : Rat} {k : Nat}
    {xs out : List α} (hs : ∀ a b, s b ≤ s a → q b ≤ q a) (hq : ∀ a ∈ xs, Near (q a) (t a) e)
    (h : TopK s k xs out) :
    ∃ rest, (out ++ rest).Perm xs ∧ ∀ a ∈ out, ∀ b ∈ rest, t b ≤ t a + 2 * e := by
  obtain ⟨rest, hp, hb⟩ := h.split
  refine ⟨rest, hp, fun a ha b hb' => ?_⟩
  have h1 := hs a b (hb a ha b hb')
  have h2 := (hq a (hp.mem_iff.1 (by simp [ha]))).1
  have h3 := (hq b (hp.mem_iff.1 (by simp [hb']))).2
  grind

/-- `score_over_slots` for several slots: zero weights are skipped, the rest are added. -/
def slotScore : List (Rat × Rat) → Rat
  | [] => 0
  | (w, x) :: rest => if w = 0 then slotScore rest else w * x + slotScore rest

/-- Skipping zero-weight slots does not change the weighted sum. -/
theorem slotScore_eq_dot (v : List (Rat × Rat)) : slotScore v = dot v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w, x⟩ := x
    simp only [slotScore, dot, ih]
    split
    · rename_i h; subst h; grind
    · rfl

/-- `sum_{i < n} f i`. -/
def S : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => S n f + f n

theorem S_add (n : Nat) (f g : Nat → Rat) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => simp only [S, ih]; grind

theorem S_mul (n : Nat) (c : Rat) (f : Nat → Rat) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih]; grind

theorem S_swap (n m : Nat) (f : Nat → Nat → Rat) :
    S n (fun i => S m fun j => f i j) = S m fun j => S n fun i => f i j := by
  induction n with
  | zero => induction m with
    | zero => rfl
    | succ m ih => simp only [S] at ih ⊢; rw [← ih]; grind
  | succ n ih => simp only [S, ih, S_add]

theorem S_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, f i = g i) : S n f = S n g := by
  rw [show f = g from funext h]

variable (D R : Nat) (V U : Nat → Nat → Rat)

/-- `x V`, the adapter's low-rank code of an item. -/
def code (x : Nat → Rat) (r : Nat) : Rat := S D fun d => x d * V d r
/-- `item_components` before normalisation: `x + (x V) U`. -/
def component (x : Nat → Rat) (d : Nat) : Rat := x d + S R fun r => code D V x r * U r d
/-- `transformed_queries`: `u + (u U^T) V^T`. -/
def query (u : Nat → Rat) (d : Nat) : Rat := u d + S R fun r => (S D fun e => u e * U r e) * V d r

/-- The serving kernel moves the adapter from the item to the user: the dot product of the
transformed query with the raw item equals that of the user with the adapted item. -/
theorem kernel_dot (u x : Nat → Rat) :
    S D (fun d => query D R V U u d * x d) = S D fun d => u d * component D R V U x d := by
  have l : ∀ d, query D R V U u d * x d =
      u d * x d + S R fun r => (S D fun e => u e * U r e) * (x d * V d r) := by
    intro d
    unfold query
    rw [show (u d + S R fun r => (S D fun e => u e * U r e) * V d r) * x d =
      u d * x d + x d * S R (fun r => (S D fun e => u e * U r e) * V d r) by grind, ← S_mul]
    congr 1; exact S_congr fun r => by grind
  have r : ∀ d, u d * component D R V U x d =
      u d * x d + S R fun r => code D V x r * (u d * U r d) := by
    intro d
    unfold component
    rw [show u d * (x d + S R fun r => code D V x r * U r d) =
      u d * x d + u d * S R (fun r => code D V x r * U r d) by grind, ← S_mul]
    congr 1; exact S_congr fun r => by grind
  rw [S_congr l, S_congr r, S_add, S_add, S_swap D R, S_swap D R]
  congr 1
  apply S_congr
  intro r
  rw [S_mul, S_mul]; unfold code; grind

/-- `serving_side_tables` computes the squared component norm without forming the component:
`|x|^2 + 2 t.(x U^T) + t^T (U U^T) t`. -/
theorem kernel_norm (x : Nat → Rat) :
    S D (fun d => component D R V U x d * component D R V U x d) =
      S D (fun d => x d * x d) + 2 * S R (fun r => code D V x r * S D fun d => x d * U r d) +
        S R fun r => S R fun q => code D V x r * (S D fun d => U r d * U q d) * code D V x q := by
  have e : ∀ d, component D R V U x d * component D R V U x d = x d * x d +
      ((S R fun r => 2 * (code D V x r * (x d * U r d))) +
        S R fun r => S R fun q => code D V x r * code D V x q * (U r d * U q d)) := by
    intro d
    have a : (S R fun r => 2 * (code D V x r * (x d * U r d))) =
        2 * x d * S R (fun r => code D V x r * U r d) := by
      rw [← S_mul]; exact S_congr fun r => by grind
    have b : (S R fun r => S R fun q => code D V x r * code D V x q * (U r d * U q d)) =
        S R (fun r => code D V x r * U r d) * S R (fun r => code D V x r * U r d) := by
      rw [← S_mul]
      apply S_congr
      intro r
      rw [show S R (fun r => code D V x r * U r d) * (code D V x r * U r d) =
        (code D V x r * U r d) * S R (fun q => code D V x q * U q d) by grind, ← S_mul]
      exact S_congr fun q => by grind
    rw [a, b]; unfold component; grind
  rw [S_congr e, S_add, S_add, S_swap D R, S_swap D R]
  have c : (S R fun r => S D fun d => 2 * (code D V x r * (x d * U r d))) =
      2 * S R (fun r => code D V x r * S D fun d => x d * U r d) := by
    rw [← S_mul]
    apply S_congr
    intro r
    rw [S_mul, S_mul]
  have f : (S R fun r => S D fun d => S R fun q => code D V x r * code D V x q * (U r d * U q d)) =
      S R fun r => S R fun q => code D V x r * (S D fun d => U r d * U q d) * code D V x q := by
    apply S_congr
    intro r
    rw [S_swap D R]
    apply S_congr
    intro q
    rw [S_mul]; grind
  rw [c, f]; grind

/-- Softmax mixing: `sum e_i c_i / sum e_i` for positive `e_i = exp(logit_i)`. -/
def mixture (n : Nat) (e c : Nat → Rat) : Rat := S n (fun i => e i * c i) / S n e

/-- A mixture score lies between the smallest and largest component cosine, whatever the gate
learned. -/
theorem mixture_between {n : Nat} {e c : Nat → Rat} {lo hi : Rat} (hn : 0 < n)
    (he : ∀ i, 0 < e i) (hc : ∀ i, lo ≤ c i ∧ c i ≤ hi) :
    lo ≤ mixture n e c ∧ mixture n e c ≤ hi := by
  have pos : ∀ m, 0 < m → 0 < S m e := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro _
      have := he m
      cases m with
      | zero => simp only [S]; grind
      | succ m => have := ih (by omega); simp only [S] at this ⊢; grind
  have bound : ∀ m, lo * S m e ≤ S m (fun i => e i * c i) ∧ S m (fun i => e i * c i) ≤ hi * S m e := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have a := Rat.mul_nonneg (a := e m) (b := c m - lo) (by have := he m; grind) (by have := hc m; grind)
      have b := Rat.mul_nonneg (a := e m) (b := hi - c m) (by have := he m; grind) (by have := hc m; grind)
      simp only [S]; constructor <;> grind
  have hp := pos n hn
  have hq : mixture n e c * S n e = S n fun i => e i * c i := Rat.div_mul_cancel (by grind)
  obtain ⟨b1, b2⟩ := bound n
  constructor
  · rw [← Rat.not_lt]; intro h
    have := Rat.mul_lt_mul_of_pos_right h hp; grind
  · rw [← Rat.not_lt]; intro h
    have := Rat.mul_lt_mul_of_pos_right h hp; grind

end Arithmetic

/-! ## The published path from one request to home-mixer candidates -/

/-- Engine configuration. The defaults are those of `launch_inference.py`, which leaves the fast
path, age trim, Bloom and topic filters off. -/
structure Engine where
  largeK : Nat := 10000
  launch : List Nat := [1]
  slice : Bool := false
  bloom : Bool := false
  topic : Bool := false
  floor : Int
  trimmed : Nat × Nat → Nat × Nat := id

def tableRanges (g : Engine) (table : List Cell) : Ranges :=
  match TwoTower.datasetRanges (table.map (·.type)) with
  | none => []
  | some rs => finalize g.trimmed rs

/-- Search every target dataset, on the fast path if it is available, and assemble the reply. -/
def run (g : Engine) (topK : Nat) (table : List Cell) : List (Nat × Cell) :=
  let rs := tableRanges g table
  let ts := targets g.topic g.launch rs
  let lists := match fastRanges g.slice g.bloom g.topic rs ts with
    | some ranges => (ts.zip ranges).map fun x => (x.1, searchSlice g.largeK x.2 table)
    | none => ts.map fun d => (d, searchMask g.floor g.largeK d table)
  serve g.largeK topK lists

/-- `DropDuplicatesFilter`: keep the first entry per post and collect the labels of the rest. -/
def candidates (xs : List (Nat × Cell)) : List (Nat × Nat × List Nat) :=
  (dedupBy (·.2.post) [] xs).map fun x =>
    (x.2.post, x.1, (xs.filter fun y => y.2.post == x.2.post).map (·.1))

/-- The published Python launcher leaves the slice switch off, so its requests take the mask path. -/
theorem default_is_mask_path (g : Engine) (h : g.slice = false) (rs : Ranges) (ts : List Nat) :
    fastRanges g.slice g.bloom g.topic rs ts = none := by simp [fastRanges, h]

/-- End to end for a HOME launch on the mask path. Take any table where HOME rows have a post ID
and scores are above the mask value. Then the reply has at most `top_k` entries, all from the table.
If at least `top_k` rows are allowed, it is exactly `top_k` allowed HOME rows, best first, and no
allowed row left out scores higher. -/
theorem home_request_contract (g : Engine) {k : Nat} {table : List Cell} (hs : g.slice = false)
    (hl : g.launch = [1]) (hk : k ≤ g.largeK)
    (hf : ∀ c ∈ table, eligible 1 c → g.floor < c.score)
    (hz : ∀ c ∈ table, eligible 1 c → c.post ≠ 0) :
    (run g k table).length ≤ k ∧ (∀ x ∈ run g k table, x.2 ∈ table ∧ x.2.post ≠ 0) ∧
    (k ≤ table.countP (eligible 1) → ∃ best, run g k table = best.map (1, ·) ∧ best.length = k ∧
      TopK Cell.score k (table.filter (eligible 1)) best) := by
  have hrun : ∃ rest : List Nat, run g k table = serve g.largeK k ((1, searchMask g.floor g.largeK 1 table) ::
      rest.map fun d => (d, searchMask g.floor g.largeK d table)) := by
    unfold run
    simp only [default_is_mask_path g hs, targets, hl]
    split
    · exact ⟨[], rfl⟩
    · split
      · exact ⟨[13], rfl⟩
      · exact ⟨[], rfl⟩
  obtain ⟨rest, e⟩ := hrun
  rw [e]
  refine ⟨serve_sound.1, fun x hx => ?_, fun hn => ?_⟩
  · obtain ⟨h0, d, hd, -, hm⟩ := serve_sound.2 x hx
    refine ⟨?_, h0⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (topK_spec _ _ _).mem hm
    · obtain ⟨d', -, rfl⟩ := List.mem_map.1 hd
      exact (topK_spec _ _ _).mem hm
  · exact first_dataset_fills _ hf hz (topK_spec _ _ _) hk hn

end ForYou.RetrievalSearch
