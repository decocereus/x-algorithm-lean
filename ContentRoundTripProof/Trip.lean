import ContentRoundTripProof.Service

/-!
One run of the scorer stage with this service on the other side.

`closed` is `RoundTripProof.closed` for the network of `Service.lean`. The steps are the same, because they use only that both routes give what `serve` says. The lemmas on the calls and on the merge
(`parted`, `merge_full`, `has_row`) are those of that file, and so are `Client`, `Reached` and `Posted`: they do not depend on the two routes. After it come the scores of the posts, one post at a time.
-/
namespace ContentRoundTripProof
open Bridge (Val FloatModel)
open ReplyPathProof (sentBack)
open RoundTripProof (Site Message Client Reached Posted Marked Fallback carried carried_seen heard_rows parted merge_full has_row own_row)
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Typed Good)
open LocalValueProof (Drawn)
open ForYou.Scoring (Arith Post')
open OutcomeProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-- **One run, there and back.** From the past `t` the stage returned `cs'`. In between `score` sent `R`, the service answered with `rows`, and `score` merged them. The fields are those of
`RoundTripProof.Round`, for the network with the parsed content dedup. -/
structure Trip (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) (E : Elsewhere α)
    (marks : List (Val α) → List (Event α) → Nat → Marks) (q : Req α) (f : Flags) (a : Ask α) (cs : List (Cand α)) (ps : List (Post' α × Extras α)) (k : Knobs α)
    (b : Built) (st : Val α) (t : Past α) (o : ColdProof.Outcome α) (R : Message α) (rows : List (Row α)) (cs' : List (Cand α)) (t' : Past α) : Prop where
  run : RankerOutcome.stage (Live fm at' M E marks) b q cs st t = .ok (.list (cs'.map Cand.enc)) t'
  /-- `R` is the request of this run: one row for each candidate, in order, with the score and the lift of the cold start, and with the payload that `RequestShape::candidate` makes from the candidate. -/
  sent : Posted fm at' M E marks q f a cs ps b o R
  /-- The last call to the ranker carried `R`. For it, at that moment, the parsed method with the parsed content dedup returned `rows`. Afterwards no service was called. -/
  call : ∃ c past more, t.calls <+: past ∧ t'.calls = past ++ ⟨"rank", [client c, clusterV (Live fm at' M E marks) k, R.enc]⟩ :: more ∧ Quiet more ∧
    serve fm (at' [client c, clusterV (Live fm at' M E marks) k, R.enc] past) (carried R.enc) = .ok (sentBack rows, [none, none])
  /-- Every call to the ranker in this run carried the same request, and no fallback was recorded: no post was without a row. -/
  calls : ∃ l, t'.calls = t.calls ++ l ∧ ∀ e ∈ l, Good (Live fm at' M E marks) q k R.enc e ∧ ¬ Fallback e
  rows_ids : rows.map (·.id) = cs.map Cand.id
  /-- `cs'` is `cs` with these rows merged. -/
  kept : RankerOutcome.Kept (Live fm at' M E marks) q cs o (some rows) cs'
  /-- The same for every field of a post. -/
  whole : ∃ ls, Marked (Live fm at' M E marks) b q cs t o ls ∧ cs' = List.zipWith Cand.keep cs (OutcomeProof.answer (Live fm at' M E marks) q cs o ls (some rows))

section
variable {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : Knobs α}

/-! ## 1. The loop -/

/-- `Posted` does not depend on the routes: the topics and the labels come from two other services, and they get the local weighted scores. -/
theorem posted_of {b : Built} {o : ColdProof.Outcome α} {R : Message α}
    (h : ∃ ts ls mk, RequestPathProof.Answered (Live fm at' M E marks) (RequestPathProof.shapeOf f a)
        [b.enc, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh (Live fm at' M E marks) q))] ts ls ∧
      (∃ vs past, mk = marks vs past) ∧ Sent E f a q cs ps o ts ls mk R) : Posted fm at' M E marks q f a cs ps b o R := by
  obtain ⟨ts, ls, mk, A, m, s⟩ := h
  have w : weigh (Live fm at' M E marks) q = weigh (RoundTripProof.World fm at' M E marks) q := weigh_any (M := M) (E := E) (marks := marks) _ _ _ _
  rw [w] at A
  exact ⟨ts, ls, mk, answered_any (M := M) (E := E) (marks := marks) _ _ _ _ A, m, s⟩

/-- **The loop closes.** `serves` is about the instances that are up: for every request that is about these candidates they send back `rows R`, with one row for each candidate. -/
theorem closed (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) (b : Built) (st : Val α) (t : Past α) (rows : Message α → List (Row α))
    (serves : ∀ o R, RankerOutcome.Local (Live fm at' M E marks) q cs p o → Drawn (Live fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R →
      (rows R).map (·.id) = cs.map Cand.id ∧ ∀ vs past, (at' vs past).down = none → serve fm (at' vs past) R.seen = .ok (sentBack (rows R), [none, none])) :
    ∃ o R cs' t', RankerOutcome.Local (Live fm at' M E marks) q cs p o ∧ Drawn (Live fm at' M E marks) q cs t o ∧
      Trip fm at' M E marks q f a cs ps k b st t o R (rows R) cs' t' := by
  have S : RankerOutcome.Setting (Live fm at' M E marks) q cs p k := setting_any (M := M) (E := E) (marks := marks) _ _ _ _ C.setting
  have calm : wants (Live fm at' M E marks) q k = false := critic_any (M := M) (E := E) (marks := marks) _ _ _ _ C.no_critic
  obtain ⟨o, t0, first, L⟩ := ColdStartSelection.contract (Live fm at' M E marks).cold S.laws (q := q.full) S.cold (cs.map Cand.full)
    (cs.map (weigh (Live fm at' M E marks) q)) (by simp) S.counts t.tick
  rw [List.map_map] at first
  have run := LocalValueProof.stage_at (Live fm at' M E marks) b q cs S st t L first
  have T : Typed (LocalValueProof.withText fm (wired fm at' M)) := ⟨C.typed.topics, C.typed.labels⟩
  have A := wired_answers (fm := fm) (at' := at') C.answers
  have A : (LocalValueProof.withText fm (wired fm at' M)).Answers := ⟨A.topics, A.labels, A.build, A.recent, A.gate, A.xds, A.dns, A.phoenix⟩
  obtain ⟨out, t', e⟩ := RequestPathProof.request_returns (fm := fm) (E := E) (marks := marks) (o := o) T C.reads C.length C.holds C.no_reply A b k { t with tick := t0 }
  obtain ⟨l, c, r⟩ := RequestPathProof.request_leaves (E := E) (marks := marks) T C.reads C.length C.holds C.no_reply b k (by rw [e]; rfl)
  obtain ⟨x, hx, name⟩ := RequestPathProof.someone_asked C.no_reply e c
  rcases r with r | ⟨ts, ls, mk, R, an0, mk0, s, good⟩
  · exact (name.elim (r x hx).1 (r x hx).2).elim
  have posted : Posted fm at' M E marks q f a cs ps b o R := posted_of ⟨ts, ls, mk, ⟨an0.topics, an0.labels⟩, mk0, s⟩
  obtain ⟨ids, sv⟩ := serves o R L ⟨t0, first⟩ posted
  obtain ⟨an, h1, ls', l1, mark, c1, n1, told, tail⟩ := parted C.no_reply e
  change t'.calls = t.calls ++ l at c
  change h1.calls = t.calls ++ l1 at c1
  -- the merge adds only calls of its own, so what was called before is in `l`
  obtain ⟨m, -, cm⟩ := (answerM_calls tail).2
  have inl : ∀ ev ∈ l1, ev ∈ l := by
    have : l = l1 ++ m := by rw [c, c1, List.append_assoc] at cm; exact List.append_cancel_left cm
    intro ev me; rw [this]; exact List.mem_append_left _ me
  have ask : ∀ {past more : List (Event α)} {ev : Event α}, t.calls <+: past → h1.calls = past ++ ev :: more → ev ∈ l := by
    rintro _ more ev ⟨z, rfl⟩ w
    rw [c1, List.append_assoc] at w
    exact inl _ (by rw [List.append_cancel_left w]; simp)
  have answer : ∀ vs past, (∃ u v, vs = [u, v, R.enc]) → (at' vs past).down = none → reach fm (at' vs past) vs = .ok (rows R) := by
    rintro vs past ⟨u, v, rfl⟩ d
    simp only [reach, d, carried_seen, sv [u, v, R.enc] past d, heard_rows]
  -- an instance that gave rows is up
  have up : ∀ vs past rs, (∃ u v, vs = [u, v, R.enc]) → reach fm (at' vs past) vs = .ok rs → (at' vs past).down = none := by
    rintro vs past rs ⟨u, v, rfl⟩ y
    cases d : (at' [u, v, R.enc] past).down with
    | none => rfl
    | some e => simp only [reach, d] at y; cases y
  have key : ∃ cl past more, an = .ok (rows R) ∧ t.calls <+: past ∧ h1.calls = past ++ ⟨"rank", [client cl, clusterV (Live fm at' M E marks) k, R.enc]⟩ :: more ∧ Quiet more ∧
      (at' [client cl, clusterV (Live fm at' M E marks) k, R.enc] past).down = none := by
    have shape : ∀ {past more : List (Event α)} {c' : String} {vs : List (Val α)}, t.calls <+: past → h1.calls = past ++ ⟨"rank", client c' :: vs⟩ :: more →
        client c' :: vs = [client c', clusterV (Live fm at' M E marks) k, R.enc] := by
      intro past more c' vs pre w
      obtain ⟨c'', h⟩ := (good _ (ask pre w)).rank rfl
      injection h with h0 h
      rw [h]
    have old : Told (Live fm at' M E marks) q k t.calls h1.calls an := told
    generalize hz : h1.calls = z at old
    cases an with
    | ok rs =>
      cases (show Heard _ q k t.calls (some rs) z from old) with
      | dns pre n y =>
        have w := shape pre hz
        rw [w] at y ⊢
        have y : Reply.gave (reach fm (at' _ _) _) = Reply.gave (Except.ok rs) := y
        have d := up _ _ rs ⟨_, _, rfl⟩ (by injection y)
        rw [answer _ _ ⟨_, _, rfl⟩ d] at y; cases y
        exact ⟨"dns", _, _, rfl, pre, rfl, n, d⟩
      | xds pre n y =>
        have w := shape pre hz
        rw [w] at y ⊢
        have y : Reply.gave (reach fm (at' _ _) _) = Reply.gave (Except.ok rs) := y
        have d := up _ _ rs ⟨_, _, rfl⟩ (by injection y)
        rw [answer _ _ ⟨_, _, rfl⟩ d] at y; cases y
        exact ⟨"xds", _, _, rfl, pre, rfl, n, d⟩
      | critic _ _ w => rw [calm] at w; cases w
    | error er =>
      cases (show Heard _ q k t.calls none z from old) with
      | dnsFailed pre n y =>
        have w := shape pre hz
        rw [w] at y
        have y : Reply.gave (reach fm (at' _ _) _) = Reply.gave (Except.error _) := y
        rw [answer _ _ ⟨_, _, rfl⟩ (U.dns _ _)] at y; cases y
      | xdsFailed pre n nf y =>
        have w := shape pre hz
        rw [w] at y
        have y : Reply.gave (reach fm (at' _ _) _) = Reply.gave (Except.error _) := y
        rcases U.xds with s | s
        · rw [nf] at s; cases s
        · rw [answer _ _ ⟨_, _, rfl⟩ (s _ _)] at y; cases y
  obtain ⟨cl, past, more, rfl, pre, w, n, d⟩ := key
  have zero : (merge (rows R) [] ((cs.map Cand.id).zip (labelled (Live fm at' M E marks) (locals (Live fm at' M E marks) q cs o) ls'))).2 = 0 := by
    refine merge_full _ _ (by rw [List.map_fst_zip (by simp [labelled_length, locals])]; exact C.once) (fun _ _ m => nomatch m) fun y m => ?_
    obtain ⟨c', mc, e'⟩ := List.mem_map.mp (List.of_mem_zip m).1
    rw [← e']; exact has_row ids mc
  have fin : out = OutcomeProof.answer (Live fm at' M E marks) q cs o ls' (some (rows R)) ∧ t' = h1 := by
    unfold answerM finish at tail
    simp only [zero, Nat.lt_irrefl, ite_false] at tail
    cases tail; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := fin
  have same : l = l1 := List.append_cancel_left (c.symm.trans c1)
  subst same
  refine ⟨o, R, _, t', L, ⟨t0, first⟩, ?_, posted, ⟨cl, past, more, pre, w, n, ?_⟩, ⟨l, c, fun ev m => ⟨good ev m, n1 ev m⟩⟩, ids,
    RankerOutcome.kept_answer (O := Live fm at' M E marks) (q := q) (RankerOutcome.scored_each L) ls' (some (rows R)), ls', ?_, rfl⟩
  · rw [run]
    show OutcomeProof.M.bind _ _ _ = _
    unfold OutcomeProof.M.bind
    rw [e]; rfl
  · rw [carried_seen]; exact sv _ _ d
  · obtain ⟨v, h0, j⟩ := mark
    exact ⟨t0, v, h0, first, j⟩

/-! ## 2. One post -/

section
variable {b : Built} {st : Val α} {t : Past α} {o : ColdProof.Outcome α} {R : Message α} {rows : List (Row α)} {cs' : List (Cand α)} {t' : Past α}

/-- **Each post has the numbers of the row with its own id**, which is the row at its own place. -/
theorem from_row (T : Trip fm at' M E marks q f a cs ps k b st t o R rows cs' t') (once : (cs.map Cand.id).Nodup) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    ∃ y r, cs'[i]? = some y ∧ rows[i]? = some r ∧ r.id = c.id ∧ y.id = c.id ∧ y.score = some r.score ∧ y.weighted = some (r.weighted.getD (weigh (Live fm at' M E marks) q c)) := by
  obtain ⟨y, hy, same, A⟩ := T.kept.each i c hc
  obtain ⟨r, hr, own, row⟩ := own_row T.rows_ids once hc
  obtain ⟨_, -, y1⟩ := A.score
  have y2 := A.weighted
  rw [row] at y1 y2
  exact ⟨y, r, hy, hr, own, by unfold Cand.id; rw [same.post], y1, y2⟩

theorem rows_count (T : Trip fm at' M E marks q f a cs ps k b st t o R rows cs' t') : rows.length = cs.length := by
  simpa using congrArg List.length T.rows_ids

/-- The scores after the stage are those of the rows. -/
theorem scores_back (T : Trip fm at' M E marks q f a cs ps k b st t o R rows cs' t') (once : (cs.map Cand.id).Nodup) : cs'.map Cand.score = rows.map fun r => some r.score := by
  have n := rows_count T
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hc : cs[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hc
    have h1 : cs'[i]? = none := List.getElem?_eq_none (by rw [T.kept.length]; exact hc)
    have h2 : rows[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2] <;> rfl
  | some c =>
    obtain ⟨y, r, hy, hr, -, -, e, -⟩ := from_row T once hc
    rw [hy, hr]
    exact congrArg some e

/-- And so are the weighted scores, if every row has one. -/
theorem weighted_back (T : Trip fm at' M E marks q f a cs ps k b st t o R rows cs' t') (once : (cs.map Cand.id).Nodup) {ws : List α}
    (hw : rows.map (·.weighted) = ws.map some) : cs'.map Cand.weighted = ws.map some := by
  have n := rows_count T
  rw [← hw]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hc : cs[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hc
    have h1 : cs'[i]? = none := List.getElem?_eq_none (by rw [T.kept.length]; exact hc)
    have h2 : rows[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2] <;> rfl
  | some c =>
    obtain ⟨y, r, hy, hr, -, -, -, e⟩ := from_row T once hc
    have h : (rows.map (·.weighted))[i]? = (ws.map some)[i]? := by rw [hw]
    rw [List.getElem?_map, List.getElem?_map, hr] at h
    obtain ⟨w, hw⟩ : ∃ w, r.weighted = some w := by
      cases z : ws[i]? with
      | none => rw [z] at h; cases h
      | some w => rw [z] at h; exact ⟨w, Option.some.inj h⟩
    rw [hy, hr]
    show some y.weighted = some r.weighted
    rw [e, hw] <;> rfl
end
end

/-! ## 3. A row with zero and no row -/

section
variable {O : OutcomeProof.Outside α} {q : Req α} {cs cs' : List (Cand α)} {o : ColdProof.Outcome α} {rows : List (Row α)}

/-- **A row counts whatever its score is, and without one the local score stays.** This is about any reply. So a row with `0.0` sets the score to zero, and a row that is left out does not. -/
theorem row_or_local (K : RankerOutcome.Kept O q cs o (some rows) cs') (once : (cs.map Cand.id).Nodup) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    ∃ y, cs'[i]? = some y ∧ (∀ r, lastRow rows c.id = some r → y.score = some r.score) ∧ (lastRow rows c.id = none → y.score = o.scores[i]?) := by
  obtain ⟨y, hy, -, A⟩ := K.each i c hc
  have first : c.id ∉ (cs.take i).map Cand.id := by
    intro m
    obtain ⟨d, hd, e⟩ := List.mem_map.mp m
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lj : j < i := by simp at hj; omega
    have lc : j < cs.length := by omega
    rw [List.getElem_take] at e
    have : j = i := by
      refine (List.Nodup.getElem_inj once (hi := by simpa using lc) (hj := by simpa using lt)).mp ?_
      rw [List.getElem_map, List.getElem_map]
      exact e.trans (congrArg Cand.id (List.getElem?_eq_some_iff.mp hc).2.symm)
    omega
  have row : rowAt cs (some rows) i c = lastRow rows c.id := by
    show (if c.id ∈ (cs.take i).map Cand.id then none else lastRow rows c.id) = _
    rw [ite_eq_right first]
  obtain ⟨s, hs, y1⟩ := A.score
  rw [row] at y1
  refine ⟨y, hy, fun r hr => ?_, fun hr => ?_⟩
  · rw [hr] at y1; exact y1
  · rw [hr] at y1; rw [hs]; exact y1

/-- **A missing row is counted.** If some post has no row, the number that `score` compares with zero before it records `missing_candidate` is not zero. -/
theorem missing_counts : ∀ (l : List (Nat × Cand α)) (seen : List Nat), (∃ x ∈ l, lastRow rows x.1 = none) → (merge rows seen l).2 ≠ 0
  | [], _, h => by obtain ⟨_, m, _⟩ := h; cases m
  | (id, c) :: l, seen, h => by
    by_cases s : id ∈ seen
    · simp only [merge, s, ite_true] <;> omega
    · cases r : lastRow rows id with
      | none => simp only [merge, s, ite_false, r] <;> omega
      | some w =>
        have h' : ∃ x ∈ l, lastRow rows x.1 = none := by
          obtain ⟨x, m, e⟩ := h
          rcases List.mem_cons.mp m with rfl | m
          · rw [show lastRow rows id = none from e] at r; cases r
          · exact ⟨x, m, e⟩
        have := missing_counts l (id :: seen) h'
        simpa only [merge, s, ite_false, r] using this

/-- **The same reply without the row of one post.** `ls` are any labels. The merge leaves the local score in that post and counts it as missing. The published service never leaves out a row (`Trip.rows_ids`), so
this is about the merge of `score` and not about a reply of that service. -/
theorem without_row (scored : o.scores.length = cs.length) (once : (cs.map Cand.id).Nodup) (ls : List (Label α)) (rows : List (Row α)) {i : Nat} {c : Cand α} (hc : cs[i]? = some c) :
    let less := rows.filter fun r => decide (r.id ≠ c.id)
    (∃ y, (List.zipWith Cand.keep cs (OutcomeProof.answer O q cs o ls (some less)))[i]? = some y ∧ y.score = o.scores[i]?) ∧
      (merge less [] ((cs.map Cand.id).zip (labelled O (locals O q cs o) ls))).2 ≠ 0 := by
  intro less
  have gone : lastRow less c.id = none := lastRow_none.mpr fun r m => of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨y, hy, -, no⟩ := row_or_local (RankerOutcome.kept_answer (O := O) (q := q) scored ls (some less)) once hc
  refine ⟨⟨y, hy, no gone⟩, missing_counts _ [] ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have h2 := List.getElem?_eq_getElem (l := labelled O (locals O q cs o) ls) (i := i) (by simpa [labelled_length, locals] using lt)
  have h1 : (cs.map Cand.id)[i]? = some c.id := by rw [List.getElem?_map, hc] <;> rfl
  exact ⟨(c.id, _), List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩), gone⟩
end

end ContentRoundTripProof
