import ReplyPathProof.Home

/-!
The whole round: the home mixer's pool, the ranker's rows for it, and what the home mixer keeps of them.

The home mixer's side is `LocalValue.lean`. That the request holds the pool (`pool`) is a condition here.
-/
namespace ReplyPathProof
open Bridge Bridge.Machine
open LocalValueProof
open ScoringInputs (Ans Fn Req Sent)
open OutcomeProof (Row)
open ForYou.Scoring (Arith Libm VmOut Post' Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- The server's answer `r`: what `rank` returns for these rows. -/
def Gives (fm : FloatModel α) (O : Outside α) (v : Server α) (q : Call α) (D : Val α) (r : List (Row α)) : Prop :=
  rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list (r.map Row.enc)], [none, none])

theorem sent_at {K : Knobs α} {is : List (Item α)} {cs : List (Sent α)} (h : cs.map (·.2) = rows K is) (i : Nat) :
    cs[i]?.map (·.2) = is[i]?.map (Item.row K) := by
  have := congrArg (·[i]?) h
  simpa [rows] using this

/-- **Without a config the reply is `copyOf`**, the reply that `LocalValue.config_off` assumes. -/
theorem copies_pool {K : Knobs α} {is : List (Item α)} {ss : List (Sent α)} (h : ss.map (·.2) = rows K is) {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α}
    (P : Pool cs o is) : copies fm ss = copyOf cs o.scores := by
  refine List.ext_getElem? fun i => ?_
  have s := sent_at h i
  unfold copies copyOf
  rw [List.getElem?_map, List.getElem?_zipWith]
  cases e : ss[i]? with
  | none =>
    rw [e] at s
    have n : is[i]? = none := by cases x : is[i]? <;> simp [x] at s ⊢
    have : cs[i]? = none := by rw [List.getElem?_eq_none_iff] at n ⊢; rw [← P.length]; exact n
    rw [this]; rfl
  | some c =>
    rw [e] at s
    obtain ⟨x, hx, ex⟩ : ∃ x, is[i]? = some x ∧ c.2 = x.row K := by
      cases y : is[i]? with
      | none => simp [y] at s
      | some x => exact ⟨x, rfl, by simpa [y] using s⟩
    have lt : i < cs.length := by rw [← P.length]; exact (List.getElem?_eq_some_iff.mp hx).1
    have hc := List.getElem?_eq_getElem lt
    have H := P.holds i _ x hc hx
    rw [hc, P.score i x hx]
    simp only [Option.map_some]
    rw [ex, ← H.id]; rfl

/-- **With a config and without heads the reply is `replyOf`**, the reply that `LocalValue.answer_or_error` assumes. -/
theorem scored_pool {K : Knobs α} {is : List (Item α)} {ss : List (Sent α)} (h : ss.map (·.2) = rows K is) {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α}
    (P : Pool cs o is) {ctx : ForYou.Scoring.Ctx α} {x : Bool} {rules : Option (Nat → α)} {head : ForYou.Scoring.Cand α → List (String × α × α)} :
    scoredRows (outOf m K ctx x rules is false head) ss = replyOf cs (rankerOut m K ctx x rules is) := by
  obtain ⟨l1, l2⟩ := ranker_lengths m K ctx x rules is
  refine List.ext_getElem? fun i => ?_
  have s := sent_at h i
  unfold scoredRows replyOf
  rw [row_at, List.zip, List.getElem?_zipWith, List.getElem?_zipWith]
  cases e : ss[i]? with
  | none =>
    rw [e] at s
    have n : is[i]? = none := by cases x : is[i]? <;> simp [x] at s ⊢
    have : cs[i]? = none := by rw [List.getElem?_eq_none_iff] at n ⊢; rw [← P.length]; exact n
    rw [this]
  | some c =>
    rw [e] at s
    obtain ⟨y, hy, ey⟩ : ∃ x, is[i]? = some x ∧ c.2 = x.row K := by
      cases y : is[i]? with
      | none => simp [y] at s
      | some x => exact ⟨x, rfl, by simpa [y] using s⟩
    have li := (List.getElem?_eq_some_iff.mp hy).1
    have lt : i < cs.length := by rw [← P.length]; exact li
    have hc := List.getElem?_eq_getElem lt
    have H := P.holds i _ y hc hy
    have h1 := List.getElem?_eq_getElem (l := (rankerOut m K ctx x rules is).scores) (i := i) (by omega)
    have h2 := List.getElem?_eq_getElem (l := (rankerOut m K ctx x rules is).weighted) (i := i) (by omega)
    rw [hc, h2]
    show (match some c, (rankerOut m K ctx x rules is).scores[i]? with | some c, some s => some (rowAt' _ i c s) | _, _ => none) = _
    rw [h1]
    simp only [rowAt', Option.bind_some, outOf, Bool.false_eq_true, ite_false, Option.bind_none, Option.getD_none, List.map_nil]
    rw [h2, ey, ← H.id]; rfl

/-! ### Rows for the posts of the pool, in any form -/

theorem pool_ids {K : Knobs α} {is : List (Item α)} {ss : List (Sent α)} (h : ss.map (·.2) = rows K is) {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α}
    (P : Pool cs o is) : ss.map (·.2.tweet_id) = cs.map OutcomeProof.Cand.id := by
  refine List.ext_getElem? fun i => ?_
  have s := sent_at h i
  simp only [List.getElem?_map]
  cases hc : cs[i]? with
  | none =>
    have : is[i]? = none := by rw [List.getElem?_eq_none_iff] at hc ⊢; rw [P.length]; exact hc
    rw [this] at s; cases e : ss[i]? <;> rw [e] at s <;> first | rfl | cases s
  | some c =>
    have lt : i < is.length := by rw [P.length]; exact (List.getElem?_eq_some_iff.mp hc).1
    have hi := List.getElem?_eq_getElem lt
    rw [hi] at s
    cases e : ss[i]? with
    | none => rw [e] at s; cases s
    | some x =>
      rw [e] at s
      have H := P.holds i c _ hc hi
      simp only [Option.map_some, Option.some.injEq] at s ⊢
      rw [s, ← H.id]; rfl

/-- **Rows with the ids of the posts, in order, and no id twice: each post gets its own row.** The rows may have heads. -/
theorem rows_kept {M : OutcomeProof.Outside α} {hq : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α} {r : List (Row α)}
    (nd : (cs.map OutcomeProof.Cand.id).Nodup) (ids : r.map (·.id) = cs.map OutcomeProof.Cand.id) {cs' : List (OutcomeProof.Cand α)}
    (h : RankerOutcome.Kept M hq cs o (some r) cs') : cs'.map (·.score) = r.map (fun x => some x.score) ∧
      ((∀ x ∈ r, x.weighted.isSome = true) → cs'.map (·.weighted) = r.map (·.weighted)) := by
  have len : r.length = cs.length := by simpa using congrArg List.length ids
  have same : List.zipWith (fun c (x : Row α) => { x with id := OutcomeProof.Cand.id c }) cs r = r := by
    refine List.ext_getElem? fun i => ?_
    have := congrArg (·[i]?) ids
    simp only [List.getElem?_map] at this
    rw [List.getElem?_zipWith]
    cases hr : r[i]? <;> cases hc : cs[i]? <;> rw [hr, hc] at this <;> simp at this ⊢
    rw [← this]
  have each : ∀ i : Nat, cs'[i]?.map OutcomeProof.Cand.score = r[i]?.map (fun x : Row α => some x.score) ∧ ((∀ x ∈ r, x.weighted.isSome = true) → cs'[i]?.map OutcomeProof.Cand.weighted = r[i]?.map OutcomeProof.Row.weighted) := by
    intro i
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [h.length]; exact hc), List.getElem?_eq_none (by omega)]; exact ⟨rfl, fun _ => rfl⟩
    | some c =>
      obtain ⟨x, hx, -, a⟩ := h.each i c hc
      obtain ⟨y, hy, e⟩ := last_of nd (fun c (x : Row α) => { x with id := OutcomeProof.Cand.id c }) (fun _ _ => rfl) r len hc
      rw [same] at e
      obtain ⟨s, -, b⟩ := a.score
      have w := a.weighted
      rw [e] at b w
      rw [hx, hy]
      refine ⟨congrArg some b, fun all => ?_⟩
      have := all y (List.mem_of_getElem? hy)
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp this
      simp only [Option.map_some, w, hz, Option.getD_some]
  exact ⟨List.ext_getElem? fun i => by simpa using (each i).1, fun all => List.ext_getElem? fun i => by simpa using (each i).2 all⟩

theorem scored_columns (out : VmOut α) (ss : List (Sent α)) (l1 : out.scores.length = ss.length) (l2 : out.weighted.length = ss.length) :
    (scoredRows out ss).map (·.score) = out.scores ∧ (scoredRows out ss).map (·.weighted) = out.weighted.map some ∧ (scoredRows out ss).map (·.id) = ss.map (·.2.tweet_id) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.ext_getElem? fun i => ?_
    unfold scoredRows; rw [List.getElem?_map, row_at]
    by_cases lt : i < ss.length
    · rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (l := out.scores) (by omega)]; rfl
  · refine List.ext_getElem? fun i => ?_
    unfold scoredRows; rw [List.getElem?_map, row_at, List.getElem?_map]
    by_cases lt : i < ss.length
    · rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l := out.scores) (by omega), List.getElem?_eq_getElem (l := out.weighted) (by omega)]
      simp [rowAt', List.getElem?_eq_getElem (l := out.weighted) (i := i) (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (l := out.weighted) (by omega)]; rfl
  · unfold scoredRows; rw [rows_ids, List.take_of_length_le (by simp; omega)]

/-- A run is explained in one way: two lists for the same reply agree on ids, scores, weighted scores, lifts and slates. -/
theorem kept_one {M : OutcomeProof.Outside α} {hq : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α} {r : Option (List (Row α))}
    {A B : List (OutcomeProof.Cand α)} (a : RankerOutcome.Kept M hq cs o r A) (b : RankerOutcome.Kept M hq cs o r B) :
    B.map OutcomeProof.Cand.id = A.map OutcomeProof.Cand.id ∧ B.map (·.score) = A.map (·.score) ∧ B.map (·.weighted) = A.map (·.weighted) ∧
      B.map (·.lift) = A.map (·.lift) ∧ B.map (·.slate) = A.map (·.slate) := by
  refine ⟨b.ids.trans a.ids.symm, ?_⟩
  have each : ∀ i : Nat, B[i]?.map OutcomeProof.Cand.score = A[i]?.map OutcomeProof.Cand.score ∧ B[i]?.map OutcomeProof.Cand.weighted = A[i]?.map OutcomeProof.Cand.weighted ∧ B[i]?.map OutcomeProof.Cand.lift = A[i]?.map OutcomeProof.Cand.lift ∧
      B[i]?.map OutcomeProof.Cand.slate = A[i]?.map OutcomeProof.Cand.slate := by
    intro i
    cases hc : cs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hc
      rw [List.getElem?_eq_none (by rw [b.length]; exact hc), List.getElem?_eq_none (by rw [a.length]; exact hc)]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some c =>
      obtain ⟨x, hx, -, p⟩ := a.each i c hc
      obtain ⟨y, hy, -, q⟩ := b.each i c hc
      obtain ⟨s, s1, s2⟩ := p.score
      obtain ⟨s', s3, s4⟩ := q.score
      rw [s1] at s3; cases s3
      rw [hx, hy]
      exact ⟨congrArg some (s4.trans s2.symm), congrArg some (q.weighted.trans p.weighted.symm), congrArg some (q.lift.trans p.lift.symm), congrArg some (q.slate.trans p.slate.symm)⟩
  exact ⟨List.ext_getElem? fun i => by simpa using (each i).1, List.ext_getElem? fun i => by simpa using (each i).2.1,
    List.ext_getElem? fun i => by simpa using (each i).2.2.1, List.ext_getElem? fun i => by simpa using (each i).2.2.2⟩

/-! ## 1. Without a config -/

/-- **The release default, from the pool to the pool.** The parsed ranker answers with a copy of the scores that it was sent, and after that answer
the home mixer's posts are exactly those after a failed call. This closes the assumption of `LocalValue.config_off` about the reply. -/
theorem off_round {O : Outside α} {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) {v : Server α} (c : v.config = false) (d : v.dpp = none)
    (q : Call α) (D : Val α) {K : Knobs α} {is : List (Item α)} (pool : q.core.candidates.map (·.2) = rows K is)
    {M : OutcomeProof.Outside α} {hq : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {o : ColdProof.Outcome α} (P : Pool cs o is)
    (nd : (cs.map OutcomeProof.Cand.id).Nodup) (len : o.scores.length = cs.length) :
    ∃ r, Gives fm O v q D r ∧ r = copyOf cs o.scores ∧ ∀ cs', RankerOutcome.Kept M hq cs o (some r) cs' → RankerOutcome.Kept M hq cs o none cs' :=
  ⟨_, no_config link c d q D, copies_pool pool P, fun _ h => copied nd len (by rw [copies_pool pool P] at h; exact h)⟩

/-- **The same as one request that is run twice**: with an error, and with the answer of the parsed `rank`. Both runs return, and the posts have
the same ids, scores and weighted scores in the same order. `off_round` says this of the relation `Kept` only. -/
theorem off_stage {O : Outside α} {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) {v : Server α} (c : v.config = false) (d : v.dpp = none)
    {M : OutcomeProof.Outside α} {hq : OutcomeProof.Req α} {cs : List (OutcomeProof.Cand α)} {p : ColdProof.Switches α} {k : OutcomeProof.Knobs α}
    (S : RankerOutcome.Setting (withText fm M) hq cs p k) (A : (withText fm M).Answers) (w : OutcomeProof.wants (withText fm M) hq k = false)
    (att : cs.head?.bind (·.attached) = none) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (b : OutcomeProof.Built) (st e : Val α) (t : OutcomeProof.Past α) :
    ∃ (o : ColdProof.Outcome α) (X : List (OutcomeProof.Cand α)) (t1 : _), (RankerOutcome.Local (withText fm M) hq cs p o ∧ Drawn (withText fm M) hq cs t o) ∧
      RankerOutcome.stage (served fm M (.error e)) b hq cs st t = .ok (.list (X.map OutcomeProof.Cand.enc)) t1 ∧ X.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
      ∀ (q : Call α) (D : Val α) {K : Knobs α} {is : List (Item α)}, q.core.candidates.map (·.2) = rows K is → Pool cs o is →
        ∃ (r : List (Row α)) (Y : List (OutcomeProof.Cand α)) (t2 : _), Gives fm O v q D r ∧
          RankerOutcome.stage (served fm M (.ok r)) b hq cs st t = .ok (.list (Y.map OutcomeProof.Cand.enc)) t2 ∧
          Y.map OutcomeProof.Cand.id = X.map OutcomeProof.Cand.id ∧ Y.map (·.score) = X.map (·.score) ∧ Y.map (·.weighted) = X.map (·.weighted) := by
  obtain ⟨o, X, t1, L, run, kept⟩ := stage_served S A w att b st t (.error e)
  refine ⟨o, X, t1, L, run, kept.ids, fun q D K is pool P => ?_⟩
  obtain ⟨o', Y, t2, L', run', kept'⟩ := stage_served S A w att b st t (.ok (copyOf cs o.scores))
  cases L.2.one L'.2
  obtain ⟨h1, h2, h3, -⟩ := kept_one kept (copied nd (RankerOutcome.scored_each L.1) kept')
  exact ⟨_, Y, t2, by have g := no_config link c d q D; rw [copies_pool pool P] at g; exact g, run', h1, h2, h3⟩

/-! ## 2. With a config, on `f64` -/

variable {pow : Float → Float → Float} {M : OutcomeProof.Outside Float} {hq : OutcomeProof.Req Float} {cs : List (OutcomeProof.Cand Float)}
  {ps : List (Post' Float × Option (Payload Float))} {K : Knobs Float} {n : Option Int} {p : ColdProof.Switches Float} {k : OutcomeProof.Knobs Float}

/-- **One request, with an error and with the answer of the parsed server.** `o` is the outcome of the cold start for this run. After an error the
posts have the local scores. After the answer of any server that meets `Values` for this pool they have the scores of its value model. The answer
is not assumed: it is what the parsed `rank` returns. -/
theorem on_round (Q : LocalValueProof.Request pow M hq cs ps K n p k) (nd : (cs.map OutcomeProof.Cand.id).Nodup) (b : OutcomeProof.Built) (st e : Val Float)
    (t : OutcomeProof.Past Float) :
    ∃ o, (RankerOutcome.Local (withText (f64 pow) M) hq cs p o ∧ Drawn (withText (f64 pow) M) hq cs t o) ∧
      (∃ (A : List (OutcomeProof.Cand Float)) (t1 : _), RankerOutcome.stage (served (f64 pow) M (.error e)) b hq cs st t = .ok (.list (A.map OutcomeProof.Cand.enc)) t1 ∧
        A.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧ A.map (·.score) = (localFinal (floatLibm pow) K (big n) (itemsOf ps o)).map some ∧
        A.map (·.weighted) = (localScores (floatLibm pow) K (big n) (itemsOf ps o)).map some) ∧
      ∀ {O : Outside Float} {H : ScoringInputs.Host Float} {v : Server Float} {q : Call Float} {D : Val Float} {s : Switches Float} {w : Float} {x : Bool}
        {head : ForYou.Scoring.Cand Float → List (String × Float × Float)},
        Values (f64 pow) (floatLibm pow) O H v q D K s w x (itemsOf ps o) head →
        ∃ (r : List (Row Float)) (B : List (OutcomeProof.Cand Float)) (t2 : _), Gives (f64 pow) O v q D r ∧
          RankerOutcome.stage (served (f64 pow) M (.ok r)) b hq cs st t = .ok (.list (B.map OutcomeProof.Cand.enc)) t2 ∧
          B.map OutcomeProof.Cand.id = cs.map OutcomeProof.Cand.id ∧
          B.map (·.score) = (rankerOut (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o)).scores.map some ∧
          B.map (·.weighted) = (rankerOut (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o)).weighted.map some := by
  obtain ⟨o, A, t1, L, run, ids, s, u⟩ := stage_error Q b st t e
  refine ⟨o, L, ⟨A, t1, run, ids, s, u⟩, ?_⟩
  intro O H v q D sw w x head V
  have len : (itemsOf ps o).length = cs.length := by simp [itemsOf, Q.length]
  obtain ⟨l1, l2⟩ := ranker_lengths (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o)
  have P := pool_of Q.length (RankerOutcome.scored_each L.1) Q.holds
  have g := (with_config (f64_reads pow) (totals_float pow) (unit_float pow) V).1
  have n : q.core.candidates.length = cs.length := by simpa using congrArg List.length (pool_ids V.pool P)
  obtain ⟨c1, c2, c3⟩ := scored_columns (outOf (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o) q.core.include_top_heads head) q.core.candidates
    (l1.trans (len.trans n.symm)) (l2.trans (len.trans n.symm))
  obtain ⟨o', B, t2, -, run', kept⟩ := stage_served Q.setting Q.answers Q.no_critic Q.no_reply b st t
    (.ok (scoredRows (outOf (floatLibm pow) K (ctxS w) x (some H.rules) (itemsOf ps o) q.core.include_top_heads head) q.core.candidates))
  obtain ⟨s', u'⟩ := rows_kept nd (c3.trans (pool_ids V.pool P)) kept
  refine ⟨_, B, t2, g, run', kept.ids, ?_, ?_⟩
  · have y := congrArg (List.map some) c1
    rw [List.map_map] at y
    exact s'.trans y
  · rw [u' ?_, c2]; · rfl
    intro y hy
    obtain ⟨z, -, e⟩ := List.mem_map.mp (c2 ▸ List.mem_map_of_mem (f := fun x : Row Float => x.weighted) hy)
    rw [← e]; rfl

end ReplyPathProof
