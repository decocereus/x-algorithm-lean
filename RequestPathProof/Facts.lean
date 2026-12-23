import RequestPathProof.Ranker

/-! What follows for the rows: how many there are, their order, and what each holds. Nothing here runs a text. -/
namespace RequestPathProof
open Bridge (Val)
open ForYou.Scoring (Arith Post' Payload RankCand)
open LocalValueProof (Item homeS)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} {E : Elsewhere α} {h : Shape} {gs : List (Given α)} {ns : List (Near α)} {ts : List (Option (Val α))} {ls : List Labels}

/-! ## 1. Number and order -/

/-- `zip` stops at the shorter of `candidates` and `local`. The lengths of topics and labels do not matter. -/
theorem rows_length : (rowsOf E h gs ns ts ls).length = min gs.length ns.length := by simp [rowsOf]

/-- Row `i` is made from candidate `i`, local result `i`, topic `i` and label `i`. -/
theorem row_at (i : Nat) : (rowsOf E h gs ns ts ls)[i]? =
    gs[i]?.bind fun g => ns[i]?.map fun n => rowOf E h g n (ts[i]?.join) (labelsAt ls n i) := by
  simp only [rowsOf, List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith]
  cases gs[i]? <;> cases ns[i]? <;> simp

theorem rows_ids : (rowsOf E h gs ns ts ls).map (·.post) = (gs.map (·.post)).take ns.length := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, row_at, List.getElem?_take, List.getElem?_map]
  by_cases lt : i < ns.length
  · simp only [lt, ite_true, List.getElem?_eq_getElem lt, Option.map_some]
    cases gs[i]? <;> rfl
  · simp only [lt, ite_false, List.getElem?_eq_none (Nat.not_lt.mp lt), Option.map_none]
    cases gs[i]? <;> rfl

/-- With equal lengths no post is lost, and the order is that of the candidates. -/
theorem rows_all (len : ns.length = gs.length) : (rowsOf E h gs ns ts ls).map (·.post) = gs.map (·.post) := by
  rw [rows_ids, len, List.take_of_length_le (by simp)]

/-! ## 2. The payload keeps what it is given -/

theorem labels_none {l : Labels} (a : l.any = false) : l = {} := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6, a7⟩ := l
  revert a; revert a1 a2 a3 a4 a5 a6 a7; decide

/-- Whether or not a payload is sent, the ranker decodes the labels of the row. -/
theorem labels_arrive (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) : (rowOf E h g n T l).sheet.labels = l := by
  unfold rowOf
  cases p : pays h g.more T l with
  | true => rfl
  | false =>
    simp only [pays, Bool.or_eq_false_iff] at p
    exact (labels_none p.1.2).symm
theorem topics_arrive (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) : (rowOf E h g n T l).sheet.topics = T := by
  unfold rowOf
  cases p : pays h g.more T l with
  | true => rfl
  | false =>
    simp only [pays, Bool.or_eq_false_iff] at p
    cases T with
    | none => rfl
    | some _ => exact absurd p.1.1.2 (by simp)

/-- **The inputs of the content dedup** are sent whenever the switch is on and the post quotes a post or has media of its own. -/
theorem dedup_arrives (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) (d : h.dedup = true) (c : (g.more.quoted.isSome || g.more.media.isSome) = true) :
    let p := (rowOf E h g n T l).sheet
    p.quoted = g.more.quoted.getD 0 ∧ p.mediaIds = (both g.more).flatMap (·.ids) ∧ p.md5s = (both g.more).flatMap (·.md5s) ∧
      p.sources = (both g.more).flatMap (·.sources) := by
  have p : pays h g.more T l = true := by simp only [pays, d, c, Bool.and_true, Bool.or_true]
  simp [rowOf, p, sheetOf, d]

/-- No bytes mean that there is nothing to read: the ranker takes the same heads as from the marks themselves. -/
theorem marks_read (r : Row α) (s : ForYou.Scoring.Scores α) : ForYou.Scoring.excludeHeads r.payload s = ForYou.Scoring.excludeHeads (some {
    reply_ineligible := r.sheet.labels.marks.reply, share_ineligible := r.sheet.labels.marks.share, click_ineligible := r.sheet.labels.marks.click }) s := by
  unfold Row.payload
  cases b : r.sheet.blank with
  | false => rfl
  | true =>
    have a : r.sheet.labels.any = false := by
      simp only [Sheet.blank, Bool.and_eq_true] at b
      simpa using b.1.1.1.2
    rw [labels_none a]; rfl

/-! ## 3. The three modes of the score -/

/-- The cached weighted score of the row is that of the candidate, not the local one. It is left out in multiplicative mode, and a fresh post has none. -/
theorem weighted_at (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) :
    (rowOf E h g n T l).weighted = if h.omitCached then none else g.post.weighted_score := rfl

theorem reads_iff (f : Flags) (a : Ask α) : readsHeads f a = false ↔ (a.cached = true ∧ a.rescore = false) ∧ topHeads f a = false ∧ f.mode ≠ "multiplicative" := by
  unfold readsHeads Ask.reuses multiplicative
  cases a.cached <;> cases a.rescore <;> cases topHeads f a <;> simp

/-- **A cached request in additive mode, without shown heads**: no debias inputs and no labels, whatever the switches say. -/
theorem cached_shape (f : Flags) (a : Ask α) (r : readsHeads f a = false) : (shapeOf f a).debias = false ∧ (shapeOf f a).ineligible = false ∧ (shapeOf f a).omitCached = false := by
  have m := ((reads_iff f a).mp r).2.2
  simp [shapeOf, r, multiplicative, m]
/-- **Every other request** follows the two switches. -/
theorem fresh_shape (f : Flags) (a : Ask α) (r : readsHeads f a = true) : (shapeOf f a).debias = f.debias ∧ (shapeOf f a).ineligible = f.ineligible := by
  simp [shapeOf, r]

/-- The two head flags: exact heads are asked for only with the shown ones. -/
theorem head_flags (f : Flags) (a : Ask α) : (exact f a = true → topHeads f a = true) ∧ (a.hoodRequest = true → topHeads f a = true ∧ exact f a = false) := by
  unfold exact topHeads shows eligible
  constructor
  · intro e; simp only [Bool.and_eq_true] at e; simp [e.1.1, e.1.2]
  · intro e; simp [e]

/-! ## 4. The rows of `LocalValue.lean` -/

/-- One row in the terms of `LocalValue.lean`. -/
theorem rank_sent (g : Given α) (n : Near α) (T : Option (Val α)) (l : Labels) {s : α} (e : n.score = some s) :
    (rowOf E h g n T l).rank = LocalValueProof.sent h.omitCached s n.lift (rowOf E h g n T l).payload g.post := by
  simp only [Row.rank, rowOf, LocalValueProof.sent, ForYou.Scoring.toRank, e]

/-- **The rows are `rows K is`**: the hypothesis of `LocalValue.ranker_source`. The payloads of `is` are those of the rows. -/
theorem rank_rows [Arith α] (K : LocalValueProof.Knobs α) (mode : h.omitCached = (homeS K).multiplicative) (is : List (Item α)) (len : is.length = gs.length) (len' : ns.length = gs.length)
    (each : ∀ (i : Nat) (g : Given α) (n : Near α) (x : Item α), gs[i]? = some g → ns[i]? = some n → is[i]? = some x →
      x.post = g.post ∧ n.score = some x.score ∧ x.lift = n.lift ∧ x.payload = (rowOf E h g n (ts[i]?.join) (labelsAt ls n i)).payload) :
    (rowsOf E h gs ns ts ls).map Row.rank = LocalValueProof.rows K is := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, row_at, LocalValueProof.rows, List.getElem?_map]
  by_cases lt : i < gs.length
  · have a := List.getElem?_eq_getElem lt
    have b := List.getElem?_eq_getElem (l := ns) (i := i) (by omega)
    have c := List.getElem?_eq_getElem (l := is) (i := i) (by omega)
    obtain ⟨e1, e2, e3, e4⟩ := each i _ _ _ a b c
    rw [a, b, c]
    simp only [Option.bind_some, Option.map_some, rank_sent _ _ _ _ e2, Item.row, e1, e3, e4, mode]
  · rw [List.getElem?_eq_none (l := gs) (Nat.not_lt.mp lt), List.getElem?_eq_none (l := is) (by omega)]; rfl

end RequestPathProof
