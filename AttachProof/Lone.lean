import AttachProof.Sent
import AttachProof.Ranked
import Bridge.Dedup

/-!
# When a repost falls back to its local score

`VMRanker` looks for a row with the **own** id of a post. This file says when a post misses, for any list, and for a list of one repost, which is
the case that the filters before the scorers leave possible: `RetweetDeduplicationFilter` keeps one post of each original.
-/
namespace AttachProof
open Bridge (Rs Val assoc)
open OutcomeProof (M Ensures Row Cand Built Knobs lastRow rowAt)
variable {F : Type} {A : Services F} {q : Query F} {k : Dials F}

/-- The score of one row, or else the local one. -/
def pickScore (rows : List (Row F)) (id : Nat) (own : Option F) : Option F := match lastRow rows id with
  | some r => some r.score
  | none => own

theorem pickScore_missing {rows : List (Row F)} {id : Nat} (h : ∀ r ∈ rows, r.id ≠ id) (own : Option F) : pickScore rows id own = own := by
  unfold pickScore; rw [OutcomeProof.lastRow_none.mpr h]

theorem pickScore_found {rows : List (Row F)} {id : Nat} (h : ∃ r ∈ rows, r.id = id) : ∃ r ∈ rows, r.id = id ∧ ∀ own, pickScore rows id own = some r.score := by
  unfold pickScore
  cases e : lastRow rows id with
  | none => obtain ⟨r, m, i⟩ := h; exact absurd i (OutcomeProof.lastRow_none.mp e r m)
  | some r => exact ⟨r, (OutcomeProof.lastRow_mem e).1, (OutcomeProof.lastRow_mem e).2, fun _ => rfl⟩

/-- **With an attached ranking**, a post whose id does not occur before it has the score of the row with its own id, and without such a row its
local score. `o` are the local scores of these posts. Nothing about the original id is in it. -/
theorem attached_score {s : ColdProof.Switches F} {ps out : List (Post F)} (h : RankLeaves A s q ps out) {a : Attach F}
    (ha : ∀ p ∈ ps, p.marks.attached = some a) : ∃ o, LocalScores A (A.outWith a) s q ps o ∧ ∀ (i : Nat) (p : Post F), ps[i]? = some p →
      p.id ∉ (ps.take i).map Post.id → ∃ p', out[i]? = some p' ∧ p'.post = p.post ∧ p'.score = pickScore a.rows p.id o.scores[i]? := by
  obtain ⟨O, x, o, r, att, loc, len, hr, each⟩ := h
  cases att with
  | none n =>
    refine ⟨⟨(views ps).map (OutcomeProof.weigh (A.outWith a) q.full), none⟩, ?_, fun i p e => ?_⟩
    · cases ps with
      | nil => exact ⟨rfl, fun _ _ => rfl, fun _ _ e => (by cases e), fun _ _ o => ⟨fun _ => none, (by intro i c e; simp at e), (by intro i c e; simp at e)⟩⟩
      | cons p ps => have := ha p (by simp); rw [n p (by simp)] at this; cases this
    · have m := List.mem_of_getElem? e
      have := ha p m; rw [n p m] at this; cases this
  | some b hb ne =>
    obtain ⟨p0, m0⟩ := List.exists_mem_of_ne_nil ps ne
    have : b = a := by have := hb p0 m0; rw [ha p0 m0] at this; exact (Option.some.inj this).symm
    subst this
    refine ⟨o, loc, fun i p e first => ?_⟩
    obtain ⟨x, hx, at_⟩ := each i p e
    refine ⟨_, hx, rfl, ?_⟩
    obtain ⟨s0, hs, sc⟩ := at_.score
    have row : rowAt (views ps) r i p.view = lastRow b.rows p.id := by
      rw [hr b rfl]
      unfold rowAt
      have : p.view.id ∉ ((views ps).take i).map Cand.id := by
        rw [← List.map_take, List.map_map]; exact first
      simp only [this, ite_false]; rfl
    rw [row] at sc
    show x.score = _
    unfold pickScore
    rw [sc]
    cases lastRow b.rows p.id with
    | none => exact hs.symm
    | some r => rfl

/-- The local score of a post that the cold start does not lift. It is computed from the post itself: its cached weighted score, or the value model. -/
theorem local_value {O : OutcomeProof.Outside F} {s : ColdProof.Switches F} {ps : List (Post F)} {o : ColdProof.Outcome F} (h : LocalScores A O s q ps o)
    {i : Nat} {p : Post F} (e : ps[i]? = some p) (still : s.enabled = false ∨ q.full.full.topic_ids ≠ [] ∨ ∀ r, o.lift ≠ some (i, r)) :
    o.scores[i]? = some (OutcomeProof.weigh O q.full p.view) := by
  have k : ∀ r, o.lift ≠ some (i, r) := by
    rcases still with d | d | d
    · intro r x; have := (h.lifted i r x).2.1; rw [d] at this; cases this
    · intro r x; exact d (h.lifted i r x).1
    · exact d
  rw [h.kept i k]; simp [e]

/-! ## Rows under one of the two ids -/

/-- If every row has the original id of some post, a post whose own id is nobody's original misses. A repost is such a post, unless it was
itself reposted by another post of the list. -/
theorem original_rows_miss {rows : List (Row F)} {ps : List (Post F)} {p : Post F} (h : ∀ r ∈ rows, ∃ p' ∈ ps, r.id = p'.original)
    (own : ∀ p' ∈ ps, p'.original ≠ p.id) (x : Option F) : pickScore rows p.id x = x :=
  pickScore_missing (fun r m => by obtain ⟨p', m', e⟩ := h r m; rw [e]; exact own p' m') x

/-- If there is a row with the own id of each post, every post has the score of a row. -/
theorem own_rows_hit {rows : List (Row F)} {ps : List (Post F)} (h : ∀ p ∈ ps, ∃ r ∈ rows, r.id = p.id) {p : Post F} (m : p ∈ ps) :
    ∃ r ∈ rows, r.id = p.id ∧ ∀ x, pickScore rows p.id x = some r.score := pickScore_found (h p m)

/-! ## A list of one post -/

theorem PhoenixLeaves.one {p : Post F} {out : List (Post F)} (h : PhoenixLeaves A q k [p] out) :
    ∃ m, out = [{ p with marks := m }] ∧ (m = p.marks ∨ m = A.blank.marks ∨ ∃ now a, m = marksOf A q k now (A.read a) (attachOf A k (A.read a)) p) := by
  cases h with
  | off | failed => exact ⟨p.marks, rfl, .inl rfl⟩
  | reset => exact ⟨_, rfl, .inr (.inl rfl)⟩
  | written _ _ now _ a => exact ⟨_, rfl, .inr (.inr ⟨now, a, rfl⟩)⟩

theorem ImmersiveLeaves.one {p : Post F} {out : List (Post F)} (h : ImmersiveLeaves A q k [p] out) : ∃ x, out = [{ p with immersive := x }] := by
  cases h with
  | off | idle | failed => exact ⟨p.immersive, rfl⟩
  | written => exact ⟨_, rfl⟩

theorem RankLeaves.one {s : ColdProof.Switches F} {p : Post F} {out : List (Post F)} (h : RankLeaves A s q [p] out) :
    ∃ p', out = [p'] ∧ p'.post = p.post ∧ p'.marks = p.marks ∧ ∀ a, p.marks.attached = some a →
      ∃ o, LocalScores A (A.outWith a) s q [p] o ∧ p'.score = pickScore a.rows p.id o.scores[0]? := by
  obtain ⟨k1, k2, -⟩ := h.keeps
  have len : out.length = 1 := by simpa using congrArg List.length k1
  obtain ⟨p', rfl⟩ := List.length_eq_one_iff.mp len
  refine ⟨p', rfl, (List.cons.inj k1).1, (List.cons.inj k2).1, fun a ha => ?_⟩
  obtain ⟨o, c, each⟩ := attached_score h (a := a) (by intro p1 m; rw [List.mem_singleton.mp m]; exact ha)
  obtain ⟨p1, e, -, sc⟩ := each 0 p rfl (by simp)
  cases e
  exact ⟨o, c, sc⟩

/-! ## What the filters leave -/

/-- The keys of the posts that `deduplicate` keeps are all different. -/
theorem firstFlags_distinct (ks seen : List Nat) :
    (((ks.zip (Bridge.firstFlags seen ks)).filter (·.2)).map (·.1)).Nodup ∧
      ∀ x ∈ ((ks.zip (Bridge.firstFlags seen ks)).filter (·.2)).map (·.1), x ∉ seen := by
  induction ks generalizing seen with
  | nil => simp [Bridge.firstFlags]
  | cons k ks ih =>
    by_cases h : k ∈ seen
    · have c : seen.contains k = true := by simpa using h
      simpa [Bridge.firstFlags, c, h] using ih seen
    · have c : seen.contains k = false := by simpa using h
      obtain ⟨a, b⟩ := ih (seen ++ [k])
      simp only [Bridge.firstFlags, c, List.zip_cons_cons, List.filter_cons, List.map_cons, List.nodup_cons, List.mem_cons, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      exact ⟨⟨fun m => b k m (by simp), a⟩, fun x m => m.elim (fun e => e ▸ h) fun m n => b x m (by simp [n])⟩

/-- **`RetweetDeduplicationFilter` leaves at most one post of each original**: the parsed filter, on any list. So a repost and its original, or two
reposts of one post, do not both go on. -/
theorem one_of_each (fm : Bridge.FloatModel F) (q : Bridge.Query F) (cs : List (Bridge.Cand F)) : ∃ (kept : List (Bridge.Cand F)) (removed : Val F),
    Bridge.runFilter (Bridge.pctx fm [("deduplicate", Bridge.dedupFn fm)]) Bridge.Src.retweetDedupFilter q cs =
      some (.struct "FilterResult" [("kept", .list (kept.map Bridge.Cand.enc)), ("removed", removed)]) ∧ (kept.map Bridge.originalId).Nodup := by
  have h := Bridge.dedup_fold Bridge.originalId (fun _ => rfl) cs cs.length 0 (cs, [], []) (by omega) rfl
  have run := Bridge.retweetDedup_source fm q cs
  unfold Bridge.dedupResult at run
  rw [← List.range_eq_range'] at h
  generalize (List.range cs.length).foldl (Bridge.dedupStep Bridge.originalId) (cs, [], []) = t at h run
  obtain ⟨h1, h2⟩ := h
  refine ⟨((t.1.zip t.2.2).filter (·.2)).map (·.1), .list (((t.1.zip t.2.2).filter (!·.2)).map fun x => x.1.enc), run.trans (congrArg some ?_), ?_⟩
  · rw [List.map_map]; rfl
  · have ks : t.1.map Bridge.originalId = cs.map Bridge.originalId := by
      have := congrArg (List.map Bridge.originalId) h1
      rw [List.map_map, List.map_map] at this; exact this
    have e : ((t.1.zip t.2.2).filter (·.2)).map (fun x => Bridge.originalId x.1) =
        (((t.1.map Bridge.originalId).zip t.2.2).filter (·.2)).map (·.1) := by
      rw [List.zip_map_left, List.filter_map, List.map_map]; rfl
    rw [List.map_map]
    show (((t.1.zip t.2.2).filter (·.2)).map (fun x => Bridge.originalId x.1)).Nodup
    rw [e, ks, h2]
    simpa using (firstFlags_distinct (cs.map Bridge.originalId) []).1
end AttachProof
