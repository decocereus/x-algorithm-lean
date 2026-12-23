import ContentProof.Whole

/-!
What the loop of the text does to the scores, as the rule of `Model.lean`, and what this rule means for one row.

* `passes_cleared`: the loop gives `cleared`.
* `cleared_is`: `cleared` is `Scoring.dedup`, whose sort is a stable one by the score alone. The text sorts by the score and then by the index.
* `greedy`: a row loses its score iff a row above it kept its own and shares a key with it.
-/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload Seen postIds mediaIds hashes hit dropScan presentDesc VmParams)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type} [Arith α]

/-! ## 1. The keys of a post -/

theorem mem_postIds (c : RankCand α) (k : Nat) : k ∈ postIds c ↔ k ≠ 0 ∧ (k = own c ∨ k = quotedOf c ∨ k ∈ list (·.source_post_ids) c) := by
  have e : (if c.retweeted_tweet_id != 0 then c.retweeted_tweet_id else c.tweet_id) = own c := by
    unfold own; by_cases h : c.retweeted_tweet_id = 0 <;> simp [h]
  unfold postIds
  rw [e, List.mem_filter]
  cases h : c.payload with
  | none =>
    have q : quotedOf c = 0 := by simp [quotedOf, h]
    have s : list (·.source_post_ids) c = [] := by simp [list, h]
    rw [q, s]
    simp only [List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨a, b⟩; exact ⟨b, .inl a⟩
    · rintro ⟨b, a | a⟩
      · exact ⟨a, b⟩
      · exact absurd a b
  | some p =>
    have q : quotedOf c = p.quoted_tweet_id := by simp [quotedOf, h]
    have s : list (·.source_post_ids) c = p.source_post_ids := by simp [list, h]
    rw [q, s]
    simp only [List.mem_cons, bne_iff_ne, ne_eq]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem mem_mediaIds (c : RankCand α) (k : Nat) : k ∈ mediaIds c ↔ k ≠ 0 ∧ k ∈ list (·.media_ids) c := by
  unfold mediaIds list
  cases c.payload <;> simp [and_comm]

theorem mem_hashes (md5 : Bool) (c : RankCand α) (k : String) : k ∈ hashes md5 c ↔ md5 = true ∧ k ≠ "" ∧ k ∈ list (·.md5s) c := by
  unfold hashes list
  cases md5 <;> cases c.payload <;> simp [and_comm]

theorem hit_iff (md5 : Bool) (seen : Seen) (c : RankCand α) : hit md5 seen c = true ↔
    (∃ k ∈ postIds c, k ∈ seen.posts) ∨ (∃ k ∈ mediaIds c, k ∈ seen.media) ∨ ∃ k ∈ hashes md5 c, k ∈ seen.md5s := by
  simp only [hit, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, or_assoc]

/-! ## 2. The tests of the text -/

theorem postHit_iff (t : State α) (c : RankCand α) : postHit t c = true ↔ ∃ k ∈ postIds c, k ∈ t.posts := by
  unfold postHit
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.contains_iff_mem, mem_postIds]
  constructor
  · rintro ((⟨z, m⟩ | ⟨z, m⟩) | ⟨k, s, z, m⟩)
    · exact ⟨_, ⟨z, .inl rfl⟩, m⟩
    · exact ⟨_, ⟨z, .inr (.inl rfl)⟩, m⟩
    · exact ⟨k, ⟨z, .inr (.inr s)⟩, m⟩
  · rintro ⟨k, ⟨z, e | e | s⟩, m⟩
    · exact .inl (.inl ⟨e ▸ z, e ▸ m⟩)
    · exact .inl (.inr ⟨e ▸ z, e ▸ m⟩)
    · exact .inr ⟨k, s, z, m⟩

theorem media_iff (t : State α) (c : RankCand α) :
    ((list (·.media_ids) c).any fun k => k != 0 && t.media.contains k) = true ↔ ∃ k ∈ mediaIds c, k ∈ t.media := by
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.contains_iff_mem, mem_mediaIds]
  constructor
  · rintro ⟨k, s, z, m⟩; exact ⟨k, ⟨z, s⟩, m⟩
  · rintro ⟨k, ⟨z, s⟩, m⟩; exact ⟨k, s, z, m⟩

theorem md5_iff (md5 : Bool) (t : State α) (c : RankCand α) :
    (md5 && (list (·.md5s) c).any fun k => k != "" && t.md5s.contains k) = true ↔ ∃ k ∈ hashes md5 c, k ∈ t.md5s := by
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.contains_iff_mem, mem_hashes]
  constructor
  · rintro ⟨on, k, s, z, m⟩; exact ⟨k, ⟨on, z, s⟩, m⟩
  · rintro ⟨k, ⟨on, z, s⟩, m⟩; exact ⟨on, k, s, z, m⟩

/-- A later test asks whether an earlier one was true. That does not change the answer of the three together. -/
theorem three_tests (a b m d : Bool) : (a || (!a && b) || (!a && !(!a && b) && m && d)) = true ↔ a = true ∨ b = true ∨ (m && d) = true := by
  cases a <;> cases b <;> cases m <;> cases d <;> decide

theorem repeated_iff (md5 : Bool) (t : State α) (c : RankCand α) : repeated md5 t c = true ↔
    (∃ k ∈ postIds c, k ∈ t.posts) ∨ (∃ k ∈ mediaIds c, k ∈ t.media) ∨ ∃ k ∈ hashes md5 c, k ∈ t.md5s := by
  unfold repeated md5Hit mediaHit
  exact (three_tests _ _ _ _).trans (or_congr (postHit_iff t c) (or_congr (media_iff t c) (md5_iff md5 t c)))

/-! ## 3. The sets of the text and those of the model -/

/-- They have the same members. The order in them is another. -/
structure Same (t : State α) (seen : Seen) : Prop where
  posts : ∀ k, k ∈ t.posts ↔ k ∈ seen.posts
  media : ∀ k, k ∈ t.media ↔ k ∈ seen.media
  md5s : ∀ k, k ∈ t.md5s ↔ k ∈ seen.md5s

theorem repeated_is {md5 : Bool} {t : State α} {seen : Seen} (S : Same t seen) (c : RankCand α) : repeated md5 t c = hit md5 seen c := by
  rw [Bool.eq_iff_iff, repeated_iff, hit_iff]
  simp only [S.posts, S.media, S.md5s]

theorem mem_addNew (s : List Nat) (x k : Nat) : k ∈ addNew s x ↔ k ∈ s ∨ k = x := by
  unfold addNew
  split
  · next h =>
    refine ⟨.inl, fun m => m.elim id fun e => ?_⟩
    rw [e]; exact List.contains_iff_mem.mp h
  · rw [List.mem_append, List.mem_singleton]
theorem mem_addId (s : List Nat) (x k : Nat) : k ∈ addId s x ↔ k ∈ s ∨ (k ≠ 0 ∧ k = x) := by
  unfold addId
  split
  · next h => exact ⟨.inl, fun m => m.elim id fun e => absurd (e.2.trans h) e.1⟩
  · next h =>
    rw [mem_addNew]
    exact ⟨fun m => m.imp id fun e => ⟨by rw [e]; exact h, e⟩, fun m => m.imp id (·.2)⟩
theorem mem_addMd5 (s : List String) (x k : String) : k ∈ addMd5 s x ↔ k ∈ s ∨ (k ≠ "" ∧ k = x) := by
  unfold addMd5
  split
  · next h => exact ⟨.inl, fun m => m.elim id fun e => absurd (e.2.trans h) e.1⟩
  · next h =>
    split
    · next h' =>
      refine ⟨.inl, fun m => m.elim id fun e => ?_⟩
      rw [e.2]; exact List.contains_iff_mem.mp h'
    · rw [List.mem_append, List.mem_singleton]
      exact ⟨fun m => m.imp id fun e => ⟨by rw [e]; exact h, e⟩, fun m => m.imp id (·.2)⟩

theorem mem_fold {β : Type} (put : List β → β → List β) (z : β) (one : ∀ s x k, k ∈ put s x ↔ k ∈ s ∨ (k ≠ z ∧ k = x)) (l : List β) :
    ∀ s k, k ∈ l.foldl put s ↔ k ∈ s ∨ (k ≠ z ∧ k ∈ l) := by
  induction l with
  | nil => intro s k; exact ⟨.inl, fun m => m.elim id fun e => absurd e.2 List.not_mem_nil⟩
  | cons x l ih =>
    intro s k
    rw [List.foldl_cons, ih, one, List.mem_cons]
    constructor
    · rintro ((a | ⟨z, e⟩) | ⟨z, m⟩)
      · exact .inl a
      · exact .inr ⟨z, .inl e⟩
      · exact .inr ⟨z, .inr m⟩
    · rintro (a | ⟨z, e | m⟩)
      · exact .inl (.inl a)
      · exact .inl (.inr ⟨z, e⟩)
      · exact .inr ⟨z, m⟩

/-- A post that stays adds its keys to both. -/
theorem keep_same {md5 : Bool} {t : State α} {seen : Seen} (S : Same t seen) (c : RankCand α) :
    Same (t.keep md5 c) ⟨postIds c ++ seen.posts, mediaIds c ++ seen.media, hashes md5 c ++ seen.md5s⟩ := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · show k ∈ (list (·.source_post_ids) c).foldl addId (addId (addId t.posts (own c)) (quotedOf c)) ↔ k ∈ postIds c ++ seen.posts
    rw [mem_fold addId 0 mem_addId, mem_addId, mem_addId, List.mem_append, mem_postIds, S.posts k]
    constructor
    · rintro (((a | ⟨z, e⟩) | ⟨z, e⟩) | ⟨z, m⟩)
      · exact .inr a
      · exact .inl ⟨z, .inl e⟩
      · exact .inl ⟨z, .inr (.inl e)⟩
      · exact .inl ⟨z, .inr (.inr m)⟩
    · rintro (⟨z, e | e | m⟩ | a)
      · exact .inl (.inl (.inr ⟨z, e⟩))
      · exact .inl (.inr ⟨z, e⟩)
      · exact .inr ⟨z, m⟩
      · exact .inl (.inl (.inl a))
  · show k ∈ (list (·.media_ids) c).foldl addId t.media ↔ k ∈ mediaIds c ++ seen.media
    rw [mem_fold addId 0 mem_addId, List.mem_append, mem_mediaIds, S.media k]
    exact ⟨fun h => h.elim .inr .inl, fun h => h.elim .inr .inl⟩
  · show k ∈ (if md5 then (list (·.md5s) c).foldl addMd5 t.md5s else t.md5s) ↔ k ∈ hashes md5 c ++ seen.md5s
    rw [List.mem_append, mem_hashes, ← S.md5s k]
    cases md5 with
    | false =>
      show k ∈ t.md5s ↔ _
      exact ⟨.inr, fun h => h.elim (fun h => absurd h.1 (by decide)) id⟩
    | true =>
      show k ∈ (list (·.md5s) c).foldl addMd5 t.md5s ↔ _
      rw [mem_fold addMd5 "" mem_addMd5]
      exact ⟨fun h => h.elim .inr fun h => .inl ⟨rfl, h⟩, fun h => h.elim (fun h => .inr h.2) .inl⟩

/-! ## 4. The loop gives the rule -/

theorem set_same (l : List (Option α)) (i : Nat) : (l.set i none)[i]? = l[i]?.map fun _ => none := by
  cases e : l[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at e
    rw [Option.map_none, List.getElem?_eq_none_iff, List.length_set]
    exact e
  | some x =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp e
    rw [Option.map_some]
    exact List.getElem?_set_self lt

/-- After the passes the score of row `j` is gone if the scan of the model drops `j`, and as before if not. -/
theorem passes_scores (md5 : Bool) (cs : List (RankCand α)) (j : Nat) (ps : List (Nat × α)) : ∀ (t : State α) (seen : Seen) (r : Nat), Same t seen →
    (j ∈ dropScan md5 cs seen (ps.map (·.1)) → (passes md5 cs r t ps).scores[j]? = t.scores[j]?.map fun _ => none) ∧
      (j ∉ dropScan md5 cs seen (ps.map (·.1)) → (passes md5 cs r t ps).scores[j]? = t.scores[j]?) := by
  induction ps with
  | nil => intro t seen r _; exact ⟨fun h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons p ps ih =>
    intro t seen r S
    cases e : cs[p.1]? with
    | none =>
      have hp : passes md5 cs r t (p :: ps) = passes md5 cs (r + 1) t ps := by simp only [passes, e]
      have hd : dropScan md5 cs seen ((p :: ps).map (·.1)) = dropScan md5 cs seen (ps.map (·.1)) := by simp only [List.map_cons, dropScan, e]
      rw [hp, hd]
      exact ih t seen (r + 1) S
    | some c =>
      have hp : passes md5 cs r t (p :: ps) = passes md5 cs (r + 1) (pass md5 t c r p.1) ps := by simp only [passes, e]
      have S' : Same { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 } seen := ⟨S.posts, S.media, S.md5s⟩
      have same := repeated_is (md5 := md5) S' c
      have one : pass md5 t c r p.1 = if repeated md5 { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 } c = true then
          { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }.clear
            (postHit { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 } c)
            (mediaHit { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 } c) r p.1
        else { t with withMedia := t.withMedia + if (list (·.media_ids) c).isEmpty then 0 else 1 }.keep md5 c := rfl
      rw [same] at one
      rw [hp]
      by_cases h : hit md5 seen c = true
      · have hd : dropScan md5 cs seen ((p :: ps).map (·.1)) = p.1 :: dropScan md5 cs seen (ps.map (·.1)) := by
          simp only [List.map_cons, dropScan, e]; exact ite_eq_left h
        rw [ite_eq_left h] at one
        have T : Same (pass md5 t c r p.1) seen := by rw [one]; exact ⟨S.posts, S.media, S.md5s⟩
        have scores : (pass md5 t c r p.1).scores = t.scores.set p.1 none := by rw [one] <;> rfl
        obtain ⟨g1, g2⟩ := ih _ seen (r + 1) T
        rw [scores] at g1 g2
        rw [hd]
        by_cases ji : j = p.1
        · subst ji
          rw [set_same] at g1 g2
          refine ⟨fun _ => ?_, fun m => absurd List.mem_cons_self m⟩
          by_cases m : p.1 ∈ dropScan md5 cs seen (ps.map (·.1))
          · rw [g1 m]
            cases t.scores[p.1]? <;> rfl
          · exact g2 m
        · rw [List.getElem?_set_ne (Ne.symm ji)] at g1 g2
          exact ⟨fun m => g1 ((List.mem_cons.mp m).resolve_left ji), fun m => g2 fun m' => m (List.mem_cons_of_mem _ m')⟩
      · have hd : dropScan md5 cs seen ((p :: ps).map (·.1)) =
            dropScan md5 cs ⟨postIds c ++ seen.posts, mediaIds c ++ seen.media, hashes md5 c ++ seen.md5s⟩ (ps.map (·.1)) := by
          simp only [List.map_cons, dropScan, e]; exact ite_eq_right h
        rw [ite_eq_right h] at one
        have T : Same (pass md5 t c r p.1) ⟨postIds c ++ seen.posts, mediaIds c ++ seen.media, hashes md5 c ++ seen.md5s⟩ := by
          rw [one]; exact keep_same S' c
        have scores : (pass md5 t c r p.1).scores = t.scores := by rw [one] <;> rfl
        have g := ih _ _ (r + 1) T
        rw [scores] at g
        rw [hd]
        exact g

/-- The same for the model. -/
theorem cleared_at (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (j : Nat) :
    (j ∈ dropped md5 cs l → (cleared md5 cs l)[j]? = l[j]?.map fun _ => none) ∧ (j ∉ dropped md5 cs l → (cleared md5 cs l)[j]? = l[j]?) := by
  have e : (cleared md5 cs l)[j]? = l[j]?.map fun s => if (dropped md5 cs l).contains j then none else s := by
    unfold cleared
    rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
    cases l[j]? with
    | none => rfl
    | some s => simp only [Option.map_some, Function.comp, Nat.zero_add]
  constructor
  · intro m
    rw [e, List.contains_iff_mem.mpr m] <;> cases l[j]? <;> rfl
  · intro m
    rw [e, Bool.eq_false_iff.mpr fun h => m (List.contains_iff_mem.mp h)] <;> cases l[j]? <;> rfl

/-- **The loop of the text gives the scores of the rule.** -/
theorem passes_cleared (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) : (passes md5 cs 0 { scores := l } (ranked l)).scores = cleared md5 cs l := by
  apply List.ext_getElem?
  intro j
  obtain ⟨a1, a2⟩ := passes_scores md5 cs j (ranked l) { scores := l } {} 0 ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  obtain ⟨b1, b2⟩ := cleared_at md5 cs l j
  by_cases m : j ∈ dropped md5 cs l
  · exact (a1 m).trans (b1 m).symm
  · exact (a2 m).trans (b2 m).symm

/-! ## 5. The sort of `Scoring.dedup` -/

theorem total_le {fm : FloatModel α} (T : Machine.Totals fm) (x y : α) : Arith.totalLe x y = true ∨ Arith.totalLe y x = true := by
  have a := T.le x y
  have b := T.le y x
  rw [T.swap x y] at b
  rw [← a, ← b]
  cases fm.total x y <;> simp [Ordering.swap]
theorem total_trans {fm : FloatModel α} (T : Machine.Totals fm) {x y z : α} (h : Arith.totalLe x y = true) (k : Arith.totalLe y z = true) : Arith.totalLe x z = true := by
  rw [← T.le] at h k ⊢; exact T.trans x y z h k

theorem present_rising (l : List (Option α)) : (present l).Pairwise fun a b => a.1 < b.1 := by
  have z : l.zipIdx.Pairwise fun a b => a.2 < b.2 := by
    have := List.pairwise_lt_range' (s := 0) (n := l.length)
    rw [← List.zipIdx_map_snd, List.pairwise_map] at this
    exact this
  unfold present
  rw [List.pairwise_filterMap]
  refine z.imp fun {a a'} lt b hb b' hb' => ?_
  obtain ⟨s, i⟩ := a
  obtain ⟨s', i'⟩ := a'
  obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨x', -, e'⟩ := Option.map_eq_some_iff.mp hb'
  rw [← e, ← e']
  exact lt

/-- A stable sort by the score alone leaves the smaller index first on a tie, if the indices rise at the start. -/
theorem stable {fm : FloatModel α} (T : Machine.Totals fm) (P : List (Nat × α)) : P.Pairwise (fun a b => a.1 < b.1) →
    (P.mergeSort fun a b => Arith.totalLe b.2 a.2).Pairwise fun a b => before a b = true := by
  have tr : ∀ a b c : Nat × α, (fun a b : Nat × α => (Arith.totalLe b.2 a.2 : Bool)) a b = true → (fun a b : Nat × α => (Arith.totalLe b.2 a.2 : Bool)) b c = true →
      (fun a b : Nat × α => (Arith.totalLe b.2 a.2 : Bool)) a c = true := fun a b c h k => total_trans T k h
  have to : ∀ a b : Nat × α, ((fun a b : Nat × α => (Arith.totalLe b.2 a.2 : Bool)) a b || (fun a b : Nat × α => (Arith.totalLe b.2 a.2 : Bool)) b a) = true := fun a b => by
    rw [Bool.or_eq_true]; exact total_le T b.2 a.2
  induction P with
  | nil => intro _; simp
  | cons x P ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨l1, l2, e1, e2, e3⟩ := List.mergeSort_cons (le := fun a b : Nat × α => Arith.totalLe b.2 a.2) tr to x P
    have s := ih h2
    have w := List.pairwise_mergeSort (le := fun a b : Nat × α => Arith.totalLe b.2 a.2) tr to (x :: P)
    have mem : ∀ c ∈ l2, c ∈ P := fun c m => by
      have : c ∈ P.mergeSort fun a b => Arith.totalLe b.2 a.2 := by rw [e2]; exact List.mem_append_right _ m
      exact List.mem_mergeSort.mp this
    rw [e2] at s
    rw [e1] at w ⊢
    obtain ⟨s1, s2, s3⟩ := List.pairwise_append.mp s
    obtain ⟨-, w2, -⟩ := List.pairwise_append.mp w
    have w3 := (List.pairwise_cons.mp w2).1
    refine List.pairwise_append.mpr ⟨s1, List.pairwise_cons.mpr ⟨fun c m => ?_, s2⟩, fun b mb c mc => ?_⟩
    · have a : Arith.totalLe c.2 x.2 = true := w3 c m
      have i := Nat.le_of_lt (h1 c (mem c m))
      simp only [before, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨a, .inr i⟩
    · rcases List.mem_cons.mp mc with e | mc
      · rw [e]
        have n : (!Arith.totalLe b.2 x.2) = true := e3 b mb
        have n' : Arith.totalLe b.2 x.2 = false := by rw [Bool.not_eq_true'] at n; exact n
        have y : Arith.totalLe x.2 b.2 = true := (total_le T x.2 b.2).resolve_right (by rw [n']; simp)
        simp only [before, Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨y, .inl n⟩
      · exact s3 b mb c mc

theorem present_unique {l : List (Option α)} {a b : Nat × α} (ma : a ∈ present l) (mb : b ∈ present l) (i : a.1 = b.1) : a = b := by
  obtain ⟨i1, x1⟩ := a
  obtain ⟨i2, x2⟩ := b
  simp only at i
  subst i
  have := ((mem_present l _ _).mp ma).1.symm.trans ((mem_present l _ _).mp mb).1
  simp only [Option.some.injEq] at this
  rw [this]

theorem desc_ranked {fm : FloatModel α} (T : Machine.Totals fm) (l : List (Option α)) : presentDesc (l.map (·.filter Arith.fin)) = ranked l := by
  have e : (l.map (·.filter Arith.fin)).zipIdx.filterMap (fun (s, i) => s.map (i, ·)) = present l := by
    rw [List.zipIdx_map, List.filterMap_map] <;>
      first
      | rfl
      | exact congrArg (fun f => List.filterMap f l.zipIdx) (funext fun p => by cases p; rfl)
  have e' : presentDesc (l.map (·.filter Arith.fin)) = (present l).mergeSort fun a b => Arith.totalLe b.2 a.2 :=
    congrArg (fun L : List (Nat × α) => L.mergeSort fun a b => Arith.totalLe b.2 a.2) e
  rw [e']
  refine ((List.mergeSort_perm _ _).trans (ranked_perm l).symm).eq_of_pairwise ?_ (stable T _ (present_rising l)) (ranked_sorted T l)
  intro a b ma mb h k
  exact present_unique ((List.mergeSort_perm _ _).mem_iff.mp ma) ((ranked_perm l).mem_iff.mp mb) (before_antisymm h k)

/-- **`cleared` is content dedup as `Scoring.lean` has it.** So what is proved there about `dedup` holds of the parsed text. -/
theorem cleared_is {fm : FloatModel α} (T : Machine.Totals fm) (p : VmParams α) (cs : List (RankCand α)) (l : List (Option α)) :
    ForYou.Scoring.dedup p cs l = if p.dedup_enabled then cleared p.dedup_md5 cs l else l := by
  unfold ForYou.Scoring.dedup
  cases p.dedup_enabled with
  | false => rfl
  | true =>
    show (l.zipIdx.map fun (s, i) => if (dropScan p.dedup_md5 cs {} ((presentDesc (l.map (·.filter Arith.fin))).map (·.1))).contains i then none else s) =
      cleared p.dedup_md5 cs l
    rw [desc_ranked T l]
    rfl

/-! ## 6. One row -/

theorem scan_sub {md5 : Bool} {cs : List (RankCand α)} (i : Nat) (os : List Nat) : ∀ seen, i ∈ dropScan md5 cs seen os → i ∈ os := by
  induction os with
  | nil => intro _ h; exact h
  | cons o os ih =>
    intro seen h
    simp only [dropScan] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · split at h
      · rcases List.mem_cons.mp h with e | h
        · rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ h)
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem pair_cons {j i o : Nat} {os : List Nat} : [j, i].Sublist (o :: os) ↔ [j, i].Sublist os ∨ (j = o ∧ i ∈ os) := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact .inl h
    | cons_cons _ h => exact .inr ⟨rfl, List.singleton_sublist.mp h⟩
  · rintro (h | ⟨e, h⟩)
    · exact .cons _ h
    · rw [e]; exact .cons_cons _ (List.singleton_sublist.mpr h)

theorem hit_more (md5 : Bool) (seen : Seen) (c d : RankCand α) :
    hit md5 ⟨postIds d ++ seen.posts, mediaIds d ++ seen.media, hashes md5 d ++ seen.md5s⟩ c = true ↔ hit md5 seen c = true ∨ Shares md5 c d := by
  rw [hit_iff, hit_iff]
  simp only [List.mem_append]
  unfold Shares
  constructor
  · rintro (⟨k, a, b | b⟩ | ⟨k, a, b | b⟩ | ⟨k, a, b | b⟩)
    · exact .inr (.inl ⟨k, a, b⟩)
    · exact .inl (.inl ⟨k, a, b⟩)
    · exact .inr (.inr (.inl ⟨k, a, b⟩))
    · exact .inl (.inr (.inl ⟨k, a, b⟩))
    · exact .inr (.inr (.inr ⟨k, a, b⟩))
    · exact .inl (.inr (.inr ⟨k, a, b⟩))
  · rintro ((⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩) | (⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩))
    · exact .inl ⟨k, a, .inr b⟩
    · exact .inr (.inl ⟨k, a, .inr b⟩)
    · exact .inr (.inr ⟨k, a, .inr b⟩)
    · exact .inl ⟨k, a, .inl b⟩
    · exact .inr (.inl ⟨k, a, .inl b⟩)
    · exact .inr (.inr ⟨k, a, .inl b⟩)

/-- The scan drops `i` iff a key of it was seen at the start, or an earlier row that is not dropped shares one. -/
theorem scan_iff (md5 : Bool) (cs : List (RankCand α)) {i : Nat} {c : RankCand α} (hc : cs[i]? = some c) (os : List Nat) : ∀ seen, os.Nodup → i ∈ os →
    (i ∈ dropScan md5 cs seen os ↔ hit md5 seen c = true ∨ ∃ j d, [j, i].Sublist os ∧ j ∉ dropScan md5 cs seen os ∧ cs[j]? = some d ∧ Shares md5 c d) := by
  induction os with
  | nil => intro _ _ m; exact absurd m List.not_mem_nil
  | cons o os ih =>
    intro seen nd m
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    by_cases io : i = o
    · subst io
      -- Nothing is before the first row.
      have first : ∀ j, ¬[j, i].Sublist (i :: os) := fun j h => (pair_cons.mp h).elim (fun h => out (h.subset (by simp))) fun h => out h.2
      by_cases h : hit md5 seen c = true
      · have hd : dropScan md5 cs seen (i :: os) = i :: dropScan md5 cs seen os := by simp only [dropScan, hc]; exact ite_eq_left h
        rw [hd]
        exact ⟨fun _ => .inl h, fun _ => List.mem_cons_self⟩
      · have hd : dropScan md5 cs seen (i :: os) = dropScan md5 cs ⟨postIds c ++ seen.posts, mediaIds c ++ seen.media, hashes md5 c ++ seen.md5s⟩ os := by
          simp only [dropScan, hc]; exact ite_eq_right h
        rw [hd]
        exact ⟨fun k => absurd (scan_sub i os _ k) out, fun k => k.elim (absurd · h) fun ⟨j, _, s, _⟩ => absurd s (first j)⟩
    · have m : i ∈ os := (List.mem_cons.mp m).resolve_left io
      cases e : cs[o]? with
      | none =>
        have hd : dropScan md5 cs seen (o :: os) = dropScan md5 cs seen os := by simp only [dropScan, e]
        rw [hd, ih seen nd m]
        refine or_congr Iff.rfl ⟨fun ⟨j, d, s, r⟩ => ⟨j, d, pair_cons.mpr (.inl s), r⟩, fun ⟨j, d, s, n, hj, r⟩ => ?_⟩
        rcases pair_cons.mp s with s | ⟨jo, -⟩
        · exact ⟨j, d, s, n, hj, r⟩
        · rw [jo, e] at hj; cases hj
      | some b =>
        by_cases h : hit md5 seen b = true
        · have hd : dropScan md5 cs seen (o :: os) = o :: dropScan md5 cs seen os := by simp only [dropScan, e]; exact ite_eq_left h
          rw [hd]
          have mem : i ∈ o :: dropScan md5 cs seen os ↔ i ∈ dropScan md5 cs seen os := ⟨fun k => (List.mem_cons.mp k).resolve_left io, List.mem_cons_of_mem _⟩
          rw [mem, ih seen nd m]
          refine or_congr Iff.rfl ⟨fun ⟨j, d, s, n, r⟩ => ⟨j, d, pair_cons.mpr (.inl s), fun k => ?_, r⟩, fun ⟨j, d, s, n, r⟩ => ?_⟩
          · rcases List.mem_cons.mp k with jo | k
            · have : j ∈ os := s.subset (by simp)
              rw [jo] at this
              exact out this
            · exact n k
          · rcases pair_cons.mp s with s | ⟨jo, -⟩
            · exact ⟨j, d, s, fun k => n (List.mem_cons_of_mem _ k), r⟩
            · exact absurd (by rw [jo]; exact List.mem_cons_self) n
        · have hd : dropScan md5 cs seen (o :: os) = dropScan md5 cs ⟨postIds b ++ seen.posts, mediaIds b ++ seen.media, hashes md5 b ++ seen.md5s⟩ os := by
            simp only [dropScan, e]; exact ite_eq_right h
          rw [hd, ih _ nd m, hit_more]
          constructor
          · rintro ((k | k) | ⟨j, d, s, r⟩)
            · exact .inl k
            · exact .inr ⟨o, b, pair_cons.mpr (.inr ⟨rfl, m⟩), fun k => out (scan_sub o os _ k), e, k⟩
            · exact .inr ⟨j, d, pair_cons.mpr (.inl s), r⟩
          · rintro (k | ⟨j, d, s, n, hj, r⟩)
            · exact .inl (.inl k)
            · rcases pair_cons.mp s with s | ⟨jo, -⟩
              · exact .inr ⟨j, d, s, n, hj, r⟩
              · rw [jo, e] at hj
                cases hj
                exact .inl (.inr r)

/-- **Row `j` comes before row `i`**: both have a finite score, and that of `j` is higher under `total_cmp`, or it is the same and `j` is the smaller index. -/
def Above (l : List (Option α)) (j i : Nat) : Prop := ∃ y x, l[j]? = some (some y) ∧ l[i]? = some (some x) ∧ Arith.fin y = true ∧ Arith.fin x = true ∧
  Arith.totalLe x y = true ∧ (Arith.totalLe y x = true → j < i)

theorem order_nodup (l : List (Option α)) : (order l).Nodup :=
  (List.Perm.map (fun p : Nat × α => p.1) (ranked_perm l)).nodup_iff.mpr (present_nodup l)
theorem mem_order (l : List (Option α)) (i : Nat) : i ∈ order l ↔ ∃ x, l[i]? = some (some x) ∧ Arith.fin x = true := by
  unfold order
  rw [List.mem_map]
  constructor
  · rintro ⟨p, m, e⟩
    rw [← e]
    exact ⟨p.2, ranked_mem m⟩
  · rintro ⟨x, e⟩
    exact ⟨(i, x), (ranked_perm l).mem_iff.mpr ((mem_present l i x).mpr e), rfl⟩

theorem pair_or {β : Type} {a b : β} (ne : a ≠ b) (L : List β) : a ∈ L → b ∈ L → [a, b].Sublist L ∨ [b, a].Sublist L := by
  induction L with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons x L ih =>
    intro ha hb
    rcases List.mem_cons.mp ha with e | ha
    · rcases List.mem_cons.mp hb with e' | hb
      · exact absurd (e.trans e'.symm) ne
      · rw [e]; exact .inl (.cons_cons _ (List.singleton_sublist.mpr hb))
    · rcases List.mem_cons.mp hb with e' | hb
      · rw [e']; exact .inr (.cons_cons _ (List.singleton_sublist.mpr ha))
      · exact (ih ha hb).imp (fun s => .cons _ s) fun s => .cons _ s

theorem above_iff {fm : FloatModel α} (T : Machine.Totals fm) (l : List (Option α)) (j i : Nat) : [j, i].Sublist (order l) ↔ Above l j i := by
  constructor
  · intro h
    have ne : j ≠ i := List.pairwise_iff_forall_sublist.mp (List.nodup_iff_pairwise_ne.mp (order_nodup l)) h
    obtain ⟨L, s, e⟩ := List.sublist_map_iff.mp h
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · simp at e
    · simp at e
    · have e : [j, i] = [a.1, b.1] := e
      have e1 : j = a.1 := (List.cons.inj e).1
      have e2 : i = b.1 := (List.cons.inj (List.cons.inj e).2).1
      have w : before a b = true := List.pairwise_iff_forall_sublist.mp (ranked_sorted T l) s
      obtain ⟨a1, a2⟩ := ranked_mem (s.subset (by simp) : a ∈ ranked l)
      obtain ⟨b1, b2⟩ := ranked_mem (s.subset (by simp) : b ∈ ranked l)
      simp only [before, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at w
      rw [← e1] at a1
      rw [← e2] at b1
      refine ⟨a.2, b.2, a1, b1, a2, b2, w.1, fun k => ?_⟩
      have le := w.2.resolve_left (by rw [k]; simp)
      omega
    · simp at e
  · rintro ⟨y, x, hj, hi, fy, fx, le, tie⟩
    have ma : (j, y) ∈ ranked l := (ranked_perm l).mem_iff.mpr ((mem_present l j y).mpr ⟨hj, fy⟩)
    have mb : (i, x) ∈ ranked l := (ranked_perm l).mem_iff.mpr ((mem_present l i x).mpr ⟨hi, fx⟩)
    have ne : ((j, y) : Nat × α) ≠ (i, x) := by
      intro e
      have e1 : j = i := congrArg Prod.fst e
      have e2 : y = x := congrArg Prod.snd e
      rw [e2] at tie
      have := tie ((total_le T x x).elim id id)
      omega
    rcases pair_or ne (ranked l) ma mb with s | s
    · exact List.Sublist.map (fun p : Nat × α => p.1) s
    · have w : before (i, x) (j, y) = true := List.pairwise_iff_forall_sublist.mp (ranked_sorted T l) s
      simp only [before, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at w
      have lt := tie w.1
      have le' := w.2.resolve_left (by rw [le]; simp)
      omega

theorem dropped_iff {fm : FloatModel α} (T : Machine.Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i : Nat} {x : α} {c : RankCand α}
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hc : cs[i]? = some c) :
    i ∈ dropped md5 cs l ↔ ∃ j d, Above l j i ∧ j ∉ dropped md5 cs l ∧ cs[j]? = some d ∧ Shares md5 c d := by
  have none' : ¬hit md5 {} c = true := by
    rw [hit_iff]
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact absurd h List.not_mem_nil
  have s := scan_iff md5 cs hc (order l) {} (order_nodup l) ((mem_order l i).mpr ⟨x, hi, fx⟩)
  refine s.trans ⟨fun h => ?_, fun ⟨j, d, a, r⟩ => .inr ⟨j, d, (above_iff T l j i).mpr a, r⟩⟩
  obtain ⟨j, d, a, r⟩ := h.resolve_left none'
  exact ⟨j, d, (above_iff T l j i).mp a, r⟩

/-- Row `j` still has its score. -/
def Stays (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (j : Nat) : Prop := ∃ y, l[j]? = some (some y) ∧ (cleared md5 cs l)[j]? = some (some y)

theorem stays_iff {md5 : Bool} {cs : List (RankCand α)} {l : List (Option α)} {j : Nat} {y : α} (h : l[j]? = some (some y)) : Stays md5 cs l j ↔ j ∉ dropped md5 cs l := by
  obtain ⟨a, b⟩ := cleared_at md5 cs l j
  constructor
  · rintro ⟨z, -, k⟩ m
    rw [a m, h, Option.map_some] at k
    cases k
  · intro m
    exact ⟨y, h, (b m).trans h⟩

/-- **The greedy rule for one row.** A row with a finite score loses it iff a row above it stays and shares a key with it. -/
theorem greedy {fm : FloatModel α} (T : Machine.Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i : Nat} {x : α} {c : RankCand α}
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hc : cs[i]? = some c) :
    ((cleared md5 cs l)[i]? = some none ↔ ∃ j d, Above l j i ∧ Stays md5 cs l j ∧ cs[j]? = some d ∧ Shares md5 c d) ∧
      ((cleared md5 cs l)[i]? = some none ∨ (cleared md5 cs l)[i]? = some (some x)) := by
  obtain ⟨a, b⟩ := cleared_at md5 cs l i
  have cl : (cleared md5 cs l)[i]? = some none ↔ i ∈ dropped md5 cs l := by
    constructor
    · intro h
      by_cases m : i ∈ dropped md5 cs l
      · exact m
      · rw [b m, hi] at h; cases h
    · intro m; rw [a m, hi] <;> rfl
  constructor
  · rw [cl, dropped_iff T md5 cs l hi fx hc]
    constructor
    · rintro ⟨j, d, u, n, r⟩
      have ⟨y, _, hj, _⟩ := u
      exact ⟨j, d, u, (stays_iff hj).mpr n, r⟩
    · rintro ⟨j, d, u, n, r⟩
      have ⟨y, _, hj, _⟩ := u
      exact ⟨j, d, u, (stays_iff hj).mp n, r⟩
  · by_cases m : i ∈ dropped md5 cs l
    · exact .inl (cl.mpr m)
    · exact .inr ((b m).trans hi)

/-- A row without a finite score is as before, and it is no row above another one (`Above`), so none of its keys counts. -/
theorem untouched (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) (i : Nat) (h : ∀ x, l[i]? = some (some x) → Arith.fin x = false) :
    (cleared md5 cs l)[i]? = l[i]? := by
  refine (cleared_at md5 cs l i).2 fun m => ?_
  obtain ⟨x, e, f⟩ := (mem_order l i).mp (scan_sub i _ _ m)
  rw [h x e] at f
  cases f

theorem cleared_length (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) : (cleared md5 cs l).length = l.length := by
  unfold cleared
  rw [List.length_map, List.length_zipIdx]

theorem shares_symm {md5 : Bool} {c d : RankCand α} : Shares md5 c d → Shares md5 d c := by
  rintro (⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩)
  · exact .inl ⟨k, b, a⟩
  · exact .inr (.inl ⟨k, b, a⟩)
  · exact .inr (.inr ⟨k, b, a⟩)

/-- **No key is left twice.** Two different rows with finite scores that stay share no key. -/
theorem apart {fm : FloatModel α} (T : Machine.Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i j : Nat} {x y : α} {c d : RankCand α} (ne : i ≠ j)
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hj : l[j]? = some (some y)) (fy : Arith.fin y = true) (hc : cs[i]? = some c) (hd : cs[j]? = some d)
    (si : Stays md5 cs l i) (sj : Stays md5 cs l j) : ¬Shares md5 c d := by
  intro s
  rcases pair_or ne (order l) ((mem_order l i).mpr ⟨x, hi, fx⟩) ((mem_order l j).mpr ⟨y, hj, fy⟩) with u | u
  · exact (stays_iff hj).mp sj ((dropped_iff T md5 cs l hj fy hd).mpr ⟨i, c, (above_iff T l i j).mp u, (stays_iff hi).mp si, hc, shares_symm s⟩)
  · exact (stays_iff hi).mp si ((dropped_iff T md5 cs l hi fx hc).mpr ⟨j, d, (above_iff T l j i).mp u, (stays_iff hj).mp sj, hd, s⟩)

/-- **The first row in the order stays.** -/
theorem best_stays {fm : FloatModel α} (T : Machine.Totals fm) (md5 : Bool) (cs : List (RankCand α)) (l : List (Option α)) {i : Nat} {x : α} {c : RankCand α}
    (hi : l[i]? = some (some x)) (fx : Arith.fin x = true) (hc : cs[i]? = some c) (top : ∀ j, ¬Above l j i) : (cleared md5 cs l)[i]? = some (some x) := by
  obtain ⟨a, b⟩ := greedy T md5 cs l hi fx hc
  exact b.resolve_left fun h => by obtain ⟨j, _, u, _⟩ := a.mp h; exact top j u

end ContentProof
