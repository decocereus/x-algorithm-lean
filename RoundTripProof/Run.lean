import RoundTripProof.Loop

/-!
One run of the scorer stage with the parsed service on the other side.

The request that `score` sends, the answer of the service to that request, and the merge are parts of one run here.
-/
namespace RoundTripProof
open Bridge (Rs Val FloatModel assoc optV)
open ReplyPathProof
open RequestPathProof (Elsewhere Marks Flags Ask Extras Sent Typed Reads' Rest Adds Good ended)
open LocalValueProof (Holds Drawn copyOf)
open ForYou.Scoring (Arith Post')
open OutcomeProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]

/-! ## 1. The calls of `score` before the merge -/

section
variable {O : OutcomeProof.Outside α} {b : Built} {q : Req α} {k : Knobs α} {cs : List (Cand α)}

/-- The metric for a missing row, or for no reply. -/
def Fallback (e : Event α) : Prop := e.name = "record_fallback"

theorem quiet_metric {g : String} (vs : List (Val α)) (h : g ≠ "record_fallback") : Adds (fun e => ¬ Fallback e) (metric g vs) := .call h _

theorem dns_quiet (r : Val α) : Adds (fun e => ¬ Fallback e) (dnsM O k r) :=
  .bind (.call (show "rank" ≠ _ by decide) _) fun a => by cases a <;> exact .pure _

theorem reply_quiet (r : Val α) : Adds (fun e => ¬ Fallback e) (replyM O b q k r) := by
  have n : ∀ {β : Type} (s : String) (v : β), Adds (fun e => ¬ Fallback e) (do note (F := α) s; pure v) := fun s v => .bind (quiet_metric _ (by decide)) fun _ => .pure _
  unfold replyM
  refine .bind ?_ fun a => ?_
  · unfold cachedM
    split
    · split
      · unfold criticM
        refine .bind (quiet_metric _ (by decide)) fun _ => .bind (.call (show "predict" ≠ _ by decide) _) fun a => ?_
        match a with
        | .error _ => exact n _ _
        | .ok none => exact n _ _
        | .ok (some a) =>
          simp only
          split
          · split <;> exact n _ _
          · exact n _ _
      · exact n _ _
    · exact .pure _
  · cases a with
    | some _ => exact .pure _
    | none =>
      have g : ∀ use : Bool, Adds (fun e => ¬ Fallback e) (if use then (do
          let vs := [client "xds", clusterV O k, r]
          match ← call ⟨"rank", vs⟩ (O.xds vs) with
          | .ok rows => pure (.ok rows)
          | .error _ =>
            if k.fallback then dnsM O k r
            else pure (.error (.ctor "format!" [.str "VMRanker xDS gRPC call failed (fallback disabled): {e}"])))
          else dnsM O k r : OutcomeProof.M α (Except (Val α) (List (Row α)))) := by
        intro use
        split
        · refine .bind (.call (show "rank" ≠ _ by decide) _) fun a => ?_
          cases a with
          | ok _ => exact .pure _
          | error _ => simp only; split; exact dns_quiet r; exact .pure _
        · exact dns_quiet r
      show Adds _ (rankM O b q k r)
      unfold rankM
      simp only
      split
      · exact .bind (.call (show "xds::use_xds_for_vm_ranker_cluster" ≠ _ by decide) _) fun u => g u
      · exact .bind (.pure _) fun u => g u

/-- A run of `score` in two parts: up to the reply `a`, and the merge. No fallback is recorded in the first part. -/
theorem parted {o : ColdProof.Outcome α} {h h' : Past α} {out : List (Cand α)} (att : cs.head?.bind (·.attached) = none) (x : scoreM O b q k cs o h = .ok out h') :
    ∃ a h1 ls l, (∃ v h0, joined (topicsM O b q cs (ColdProof.flts (cs.map (weigh O q)))) (labelsM O b q cs (ColdProof.flts (cs.map (weigh O q)))) h = .ok (v, ls) h0) ∧
      h1.calls = h.calls ++ l ∧ (∀ e ∈ l, ¬ Fallback e) ∧ Told O q k h.calls h1.calls a ∧
      answerM cs (labelled O (locals O q cs o) ls) a h1 = .ok out h' := by
  unfold scoreM at x
  rw [att] at x
  unfold askM at x
  obtain ⟨p, h1, e1, x⟩ := bind_ok x
  obtain ⟨req, h2, e2, x⟩ := bind_ok x
  obtain ⟨_, h3, e3, x⟩ := bind_ok x
  obtain ⟨_, h4, e4, x⟩ := bind_ok x
  obtain ⟨a, h5, e5, x⟩ := bind_ok x
  have a1 : Adds (fun e => ¬ Fallback e) (joined (topicsM O b q cs (ColdProof.flts (cs.map (weigh O q)))) (labelsM O b q cs (ColdProof.flts (cs.map (weigh O q))))) := by
    refine .joined ?_ ?_
    · unfold topicsM; simp only []; split
      · exact .map _ (.call (show "candidate_topics" ≠ _ by decide) _)
      · exact .pure _
    · unfold labelsM; simp only []; split
      · exact .call (show "post_labels" ≠ _ by decide) _
      · exact .pure _
  have a4 : Adds (fun e => ¬ Fallback e) (staleM O q) := by
    unfold staleM; split
    · refine .bind (.call (show "has_recent_served_response" ≠ _ by decide) _) fun a => ?_
      cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact quiet_metric _ (by decide)
      · exact .pure _
    · exact .pure _
  obtain ⟨l1, c1, n1⟩ := a1 _ _ (by rw [e1]; rfl)
  obtain ⟨l2, c2, n2⟩ := (Adds.call (P := fun e => ¬ Fallback e) (e := ⟨"build", _⟩) (show "build" ≠ _ by decide) _) _ _ (by rw [e2]; rfl)
  obtain ⟨l3, c3, n3⟩ := (quiet_metric (g := "record_request") _ (by decide)) _ _ (by rw [e3]; rfl)
  obtain ⟨l4, c4, n4⟩ := a4 _ _ (by rw [e4]; rfl)
  obtain ⟨l5, c5, n5⟩ := (reply_quiet (O := O) (b := b) (q := q) (k := k) req) _ _ (by rw [e5]; rfl)
  have pre : h4.calls = h.calls ++ (l1 ++ l2 ++ l3 ++ l4) := by rw [c4, c3, c2, c1]; simp
  refine ⟨a, h5, p.2, l1 ++ l2 ++ l3 ++ l4 ++ l5, ⟨p.1, h1, e1⟩, by rw [c5, pre]; simp, ?_, (reply_told e5).older (by rw [pre]; exact List.prefix_append _ _), x⟩
  intro e m
  simp only [List.mem_append] at m
  rcases m with (((m | m) | m) | m) | m
  · exact n1 e m
  · exact n2 e m
  · exact n3 e m
  · exact n4 e m
  · exact n5 e m

/-- If every post has a row and no id repeats, the merge counts no missing row. -/
theorem merge_full {rows : List (Row α)} : ∀ (l : List (Nat × Cand α)) (seen : List Nat), (l.map (·.1)).Nodup → (∀ x ∈ l, x.1 ∉ seen) →
    (∀ x ∈ l, (lastRow rows x.1).isSome) → (merge rows seen l).2 = 0
  | [], _, _, _, _ => rfl
  | (id, c) :: l, seen, nd, new, has => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have h := merge_full l (id :: seen) nd.2 (fun x m => by
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => nd.1 (e ▸ List.mem_map_of_mem m), new x (List.mem_cons_of_mem _ m)⟩) fun x m => has x (List.mem_cons_of_mem _ m)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (has (id, c) List.mem_cons_self)
    simp only [merge, new (id, c) List.mem_cons_self, ite_false, hr, h]

theorem has_row {rows : List (Row α)} (ids : rows.map (·.id) = cs.map Cand.id) {c : Cand α} (m : c ∈ cs) : (lastRow rows c.id).isSome := by
  have : c.id ∈ rows.map (·.id) := by rw [ids]; exact List.mem_map_of_mem m
  obtain ⟨r, hr, e⟩ := List.mem_map.mp this
  unfold lastRow
  rw [List.find?_isSome]
  exact ⟨r, List.mem_reverse.mpr hr, by simpa using e⟩
end

/-! ## 2. The run -/

/-- **The home mixer with the parsed value model, the parsed request and the parsed service.** -/
abbrev World (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) (E : Elsewhere α)
    (marks : List (Val α) → List (Event α) → Nat → Marks) : OutcomeProof.Outside α := RankRequestPath.filled fm (wired fm at' M) E marks

/-- **The ranker is reached.** The instances that DNS gives are up. Those of xDS are up too, unless `VMRankerEnableFallback` is on: then each of them may be down, because
DNS is tried after it. -/
structure Reached (at' : List (Val α) → List (Event α) → Site α) (k : Knobs α) : Prop where
  dns : ∀ vs past, (at' (client "dns" :: vs) past).down = none
  xds : k.fallback = true ∨ ∀ vs past, (at' (client "xds" :: vs) past).down = none

/-- What is assumed of the client side. `cs` are the candidates, and `ps` are their posts. -/
structure Client (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) (E : Elsewhere α)
    (marks : List (Val α) → List (Event α) → Nat → Marks) (q : Req α) (f : Flags) (a : Ask α) (cs : List (Cand α)) (ps : List (Post' α × Extras α))
    (p : ColdProof.Switches α) (k : Knobs α) : Prop where
  /-- The conditions of `RankerOutcome.lean`: the cold start, the tables of the switches, and follower counts in `i32`. -/
  setting : RankerOutcome.Setting (World fm at' M E marks) q cs p k
  /-- The answers for topics and labels have their Rust types. -/
  typed : Typed M
  /-- The query holds `f` and `a`, and the candidates hold `ps`. -/
  reads : Reads' q f a
  length : ps.length = cs.length
  holds : ∀ (i : Nat) c p, cs[i]? = some c → ps[i]? = some p → Holds c p.1 ∧ Rest c p.1 p.2
  /-- No reply is attached to the first candidate. -/
  no_reply : cs.head?.bind (·.attached) = none
  /-- The cached critic is not asked instead of the ranker. -/
  no_critic : wants (World fm at' M E marks) q k = false
  /-- All other services answer, if only with an error. -/
  answers : M.Answers
  /-- No post stands twice in the list. -/
  once : (cs.map Cand.id).Nodup

/-- **`R` is the request of this run**: it is about the candidates, with the topics and the labels that the two services gave and the marks of `marks`. -/
def Posted (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) (E : Elsewhere α)
    (marks : List (Val α) → List (Event α) → Nat → Marks) (q : Req α) (f : Flags) (a : Ask α) (cs : List (Cand α)) (ps : List (Post' α × Extras α))
    (b : Built) (o : ColdProof.Outcome α) (R : Message α) : Prop :=
  ∃ ts ls mk, RequestPathProof.Answered (World fm at' M E marks) (RequestPathProof.shapeOf f a)
      [b.enc, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh (World fm at' M E marks) q))] ts ls ∧
    (∃ vs past, mk = marks vs past) ∧ Sent E f a q cs ps o ts ls mk R

/-- `ls` are the labels that `score` got in this run, before it asked the ranker. -/
def Marked (O : OutcomeProof.Outside α) (b : Built) (q : Req α) (cs : List (Cand α)) (t : Past α) (o : ColdProof.Outcome α) (ls : List (Label α)) : Prop :=
  ∃ t0 v h0, ColdProof.coldStartFn O.cold [ColdProof.scorer, q.enc, .list (cs.map Cand.enc), ColdProof.flts (cs.map (weigh O q))] t.tick = .ok o.enc t0 ∧
    joined (topicsM O b q cs (ColdProof.flts (cs.map (weigh O q)))) (labelsM O b q cs (ColdProof.flts (cs.map (weigh O q)))) { t with tick := t0 } = .ok (v, ls) h0

/-- **One run, there and back.** From the past `t` the stage returned `cs'`. In between `score` sent `R`, the service answered with `rows`, and `score` merged them. -/
structure Round (fm : FloatModel α) (at' : List (Val α) → List (Event α) → Site α) (M : OutcomeProof.Outside α) (E : Elsewhere α)
    (marks : List (Val α) → List (Event α) → Nat → Marks) (q : Req α) (f : Flags) (a : Ask α) (cs : List (Cand α)) (ps : List (Post' α × Extras α)) (k : Knobs α)
    (b : Built) (st : Val α) (t : Past α) (o : ColdProof.Outcome α) (R : Message α) (rows : List (Row α)) (cs' : List (Cand α)) (t' : Past α) : Prop where
  run : RankerOutcome.stage (World fm at' M E marks) b q cs st t = .ok (.list (cs'.map Cand.enc)) t'
  /-- `R` has one row for each candidate, in order, with the score and the lift that the cold start gave (`o`). -/
  sent : Posted fm at' M E marks q f a cs ps b o R
  /-- The last call to the ranker carried `R`. What the parsed method returned for it, at that moment, is `rows`. Afterwards no service was called. -/
  call : ∃ c past more, t.calls <+: past ∧ t'.calls = past ++ ⟨"rank", [client c, clusterV (World fm at' M E marks) k, R.enc]⟩ :: more ∧ Quiet more ∧
    (at' [client c, clusterV (World fm at' M E marks) k, R.enc] past).serve fm (carried R.enc) = .ok (sentBack rows, [none, none])
  /-- Every call to the ranker in this run carried the same request, and no fallback was recorded: no post was without a row. -/
  calls : ∃ l, t'.calls = t.calls ++ l ∧ ∀ e ∈ l, Good (World fm at' M E marks) q k R.enc e ∧ ¬ Fallback e
  rows_ids : rows.map (·.id) = cs.map Cand.id
  /-- `cs'` is `cs` with these rows merged. -/
  kept : RankerOutcome.Kept (World fm at' M E marks) q cs o (some rows) cs'
  /-- The same for every field of a post: `cs'` is what `score` makes of the local scores, the labels of this run and these rows. -/
  whole : ∃ ls, Marked (World fm at' M E marks) b q cs t o ls ∧ cs' = List.zipWith Cand.keep cs (OutcomeProof.answer (World fm at' M E marks) q cs o ls (some rows))

section
variable {fm : FloatModel α} {at' : List (Val α) → List (Event α) → Site α} {M : OutcomeProof.Outside α} {E : Elsewhere α}
  {marks : List (Val α) → List (Event α) → Nat → Marks} {q : Req α} {f : Flags} {a : Ask α} {cs : List (Cand α)} {ps : List (Post' α × Extras α)}
  {p : ColdProof.Switches α} {k : Knobs α}

/-- **The loop closes.** `serves` is about the instances that are up: for every request that is about these candidates they send back `rows R`, with one row for each candidate. -/
theorem closed (C : Client fm at' M E marks q f a cs ps p k) (U : Reached at' k) (b : Built) (st : Val α) (t : Past α) (rows : Message α → List (Row α))
    (serves : ∀ o R, RankerOutcome.Local (World fm at' M E marks) q cs p o → Drawn (World fm at' M E marks) q cs t o → Posted fm at' M E marks q f a cs ps b o R →
      (rows R).map (·.id) = cs.map Cand.id ∧ ∀ vs past, (at' vs past).down = none → (at' vs past).serve fm R.seen = .ok (sentBack (rows R), [none, none])) :
    ∃ o R cs' t', RankerOutcome.Local (World fm at' M E marks) q cs p o ∧ Drawn (World fm at' M E marks) q cs t o ∧
      Round fm at' M E marks q f a cs ps k b st t o R (rows R) cs' t' := by
  obtain ⟨o, t0, first, L⟩ := ColdStartSelection.contract (World fm at' M E marks).cold C.setting.laws (q := q.full) C.setting.cold (cs.map Cand.full)
    (cs.map (weigh (World fm at' M E marks) q)) (by simp) C.setting.counts t.tick
  rw [List.map_map] at first
  have run := LocalValueProof.stage_at (World fm at' M E marks) b q cs C.setting st t L first
  have T : Typed (LocalValueProof.withText fm (wired fm at' M)) := ⟨C.typed.topics, C.typed.labels⟩
  have A := wired_answers (fm := fm) (at' := at') C.answers
  have A : (LocalValueProof.withText fm (wired fm at' M)).Answers := ⟨A.topics, A.labels, A.build, A.recent, A.gate, A.xds, A.dns, A.phoenix⟩
  obtain ⟨out, t', e⟩ := RequestPathProof.request_returns (fm := fm) (E := E) (marks := marks) (o := o) T C.reads C.length C.holds C.no_reply A b k { t with tick := t0 }
  obtain ⟨l, c, r⟩ := RequestPathProof.request_leaves (E := E) (marks := marks) T C.reads C.length C.holds C.no_reply b k (by rw [e]; rfl)
  obtain ⟨x, hx, name⟩ := RequestPathProof.someone_asked C.no_reply e c
  rcases r with r | ⟨ts, ls, mk, R, an0, mk0, s, good⟩
  · exact (name.elim (r x hx).1 (r x hx).2).elim
  have posted : Posted fm at' M E marks q f a cs ps b o R := ⟨ts, ls, mk, ⟨an0.topics, an0.labels⟩, mk0, s⟩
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
  have answer : ∀ vs past, (∃ u v, vs = [u, v, R.enc]) → (at' vs past).down = none → (at' vs past).reach fm vs = .ok (rows R) := by
    rintro vs past ⟨u, v, rfl⟩ d
    simp only [Site.reach, d, carried_seen, sv [u, v, R.enc] past d, heard_rows]
  -- an instance that gave rows is up
  have up : ∀ vs past rs, (∃ u v, vs = [u, v, R.enc]) → (at' vs past).reach fm vs = .ok rs → (at' vs past).down = none := by
    rintro vs past rs ⟨u, v, rfl⟩ y
    cases d : (at' [u, v, R.enc] past).down with
    | none => rfl
    | some e => simp only [Site.reach, d] at y; cases y
  have key : ∃ cl past more, an = .ok (rows R) ∧ t.calls <+: past ∧ h1.calls = past ++ ⟨"rank", [client cl, clusterV (World fm at' M E marks) k, R.enc]⟩ :: more ∧ Quiet more ∧
      (at' [client cl, clusterV (World fm at' M E marks) k, R.enc] past).down = none := by
    have shape : ∀ {past more : List (Event α)} {c' : String} {vs : List (Val α)}, t.calls <+: past → h1.calls = past ++ ⟨"rank", client c' :: vs⟩ :: more →
        client c' :: vs = [client c', clusterV (World fm at' M E marks) k, R.enc] := by
      intro past more c' vs pre w
      obtain ⟨c'', h⟩ := (good _ (ask pre w)).rank rfl
      injection h with h0 h
      rw [h]
    have old : Told (World fm at' M E marks) q k t.calls h1.calls an := told
    generalize hz : h1.calls = z at old
    cases an with
    | ok rs =>
      cases (show Heard _ q k t.calls (some rs) z from old) with
      | dns pre n y =>
        have w := shape pre hz
        rw [w] at y ⊢
        have y : Reply.gave ((at' _ _).reach fm _) = Reply.gave (Except.ok rs) := y
        have d := up _ _ rs ⟨_, _, rfl⟩ (by injection y)
        rw [answer _ _ ⟨_, _, rfl⟩ d] at y; cases y
        exact ⟨"dns", _, _, rfl, pre, rfl, n, d⟩
      | xds pre n y =>
        have w := shape pre hz
        rw [w] at y ⊢
        have y : Reply.gave ((at' _ _).reach fm _) = Reply.gave (Except.ok rs) := y
        have d := up _ _ rs ⟨_, _, rfl⟩ (by injection y)
        rw [answer _ _ ⟨_, _, rfl⟩ d] at y; cases y
        exact ⟨"xds", _, _, rfl, pre, rfl, n, d⟩
      | critic _ _ w => rw [C.no_critic] at w; cases w
    | error er =>
      cases (show Heard _ q k t.calls none z from old) with
      | dnsFailed pre n y =>
        have w := shape pre hz
        rw [w] at y
        have y : Reply.gave ((at' _ _).reach fm _) = Reply.gave (Except.error _) := y
        rw [answer _ _ ⟨_, _, rfl⟩ (U.dns _ _)] at y; cases y
      | xdsFailed pre n nf y =>
        have w := shape pre hz
        rw [w] at y
        have y : Reply.gave ((at' _ _).reach fm _) = Reply.gave (Except.error _) := y
        rcases U.xds with s | s
        · rw [nf] at s; cases s
        · rw [answer _ _ ⟨_, _, rfl⟩ (s _ _)] at y; cases y
  obtain ⟨cl, past, more, rfl, pre, w, n, d⟩ := key
  have zero : (merge (rows R) [] ((cs.map Cand.id).zip (labelled (World fm at' M E marks) (locals (World fm at' M E marks) q cs o) ls'))).2 = 0 := by
    refine merge_full _ _ (by rw [List.map_fst_zip (by simp [labelled_length, locals])]; exact C.once) (fun _ _ m => nomatch m) fun y m => ?_
    obtain ⟨c', mc, e'⟩ := List.mem_map.mp (List.of_mem_zip m).1
    rw [← e']; exact has_row ids mc
  have fin : out = OutcomeProof.answer (World fm at' M E marks) q cs o ls' (some (rows R)) ∧ t' = h1 := by
    unfold answerM finish at tail
    simp only [zero, Nat.lt_irrefl, ite_false] at tail
    cases tail; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := fin
  have same : l = l1 := List.append_cancel_left (c.symm.trans c1)
  subst same
  refine ⟨o, R, _, t', L, ⟨t0, first⟩, ?_, posted, ⟨cl, past, more, pre, w, n, ?_⟩, ⟨l, c, fun ev m => ⟨good ev m, n1 ev m⟩⟩, ids,
    RankerOutcome.kept_answer (O := World fm at' M E marks) (q := q) (RankerOutcome.scored_each L) ls' (some (rows R)), ls', ?_, rfl⟩
  · rw [run]
    show OutcomeProof.M.bind _ _ _ = _
    unfold OutcomeProof.M.bind
    rw [e]; rfl
  · rw [carried_seen]; exact sv _ _ d
  · obtain ⟨v, h0, j⟩ := mark
    exact ⟨t0, v, h0, first, j⟩
end

end RoundTripProof
