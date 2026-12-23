import AttachProof.Loop
import RankerOutcome

/-!
The scorer after these two is `VMRanker`, whose text `OutcomeProof` runs.

Its candidates have no `critic_cache_blob`. If nothing is attached this does not matter: the encodings are equal, and every theorem of
`RankerOutcome.lean` is about these posts. If Phoenix attached a ranking, this file runs the parsed `score` again, on the full posts.
-/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out go next within need stuck call metric optV u64 usz okV errV fieldOf setField mapF client result respV
  after Row Cand Req Built Knobs scoreFn scoreM localFn slatesFn slates weigh localOne locals liftOf merge finish around during lap loop
  lift lastRow mapFind mapDrop mapF_pure rest rest_none rest_some)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
variable {F : Type} (A : Services F)

/-! ## Reading a full post -/

section
variable (p : Post F)
local macro "field" : tactic => `(tactic| (rw [post_eq]; simp [Post.fields, Post.extra, fieldOf, setField, assoc, setAssoc]))
@[attach] theorem f_weighted : fieldOf "weighted_score" p.enc = some (optV .flt p.weighted) := by field
@[attach] theorem f_negative : fieldOf "negative_sentiment" p.enc = some (.bool p.negative) := by field
@[attach] theorem f_quality : fieldOf "video_quality" p.enc = some p.quality := by field
@[attach] theorem f_slate : fieldOf "slate_context" p.enc = some (optV _root_.id p.slate) := by field
@[attach] theorem a_response (a : Attach F) : fieldOf "response" a.enc = some (respV a.rows) := by simp [Attach.enc, fieldOf, assoc]
end

/-- The attached ranking with its blob, put back into a post that has lost the blob. -/
def restore (a : Attach F) (v : Val F) : Val F := (setField "ranker_vm_rank" (.some a.enc) v).getD v

theorem restore_view {p : Post F} {a : Attach F} (h : p.marks.attached = some a) : restore a p.view.enc = p.enc := by
  unfold restore
  rw [OutcomeProof.enc_eq, post_eq]
  simp [Cand.fields, Post.view, Post.fields, Post.extra, setField, setAssoc, h]
  rfl

/-- The outside for `VMRanker` when `a` is attached to every post. `value_model::weighted_score` gets the full post. -/
def Services.outWith (a : Attach F) : OutcomeProof.Outside F := { A.out with value := fun q v => A.out.value q (restore a v) }

variable (b : Built) (q : Req F) (ps : List (Post F)) (a : Attach F)

abbrev views (ps : List (Post F)) : List (Cand F) := ps.map Post.view
abbrev weights : List F := (views ps).map (weigh (A.outWith a) q)

theorem slates_post : slatesFn A.out [q.enc, postsV ps] = pure (optV .list (slates q (views ps))) := by
  unfold slatesFn OutcomeProof.Src.slates
  runs []
  rw [mapF_pure _ Post.enc (fun c => optV _root_.id c.marks.served) ps (fun c _ => by runs [])]
  runs [OutcomeProof.allSome_map]
  unfold slates views
  have e1 : (ps.map Post.view).mapM (fun c : Cand F => c.served) = ps.mapM fun p => p.marks.served := by rw [List.mapM_map]; rfl
  have e2 : (ps.map Post.view).mapM (fun c : Cand F => c.slate) = ps.mapM fun p => p.slate := by rw [List.mapM_map]; rfl
  rw [e1, e2]
  cases s : ps.mapM fun p => p.marks.served with
  | some l => runs []
  | none =>
    cases r : q.reuses with
    | false => runs [OutcomeProof.reuses_run, r]
    | true =>
      runs [OutcomeProof.reuses_run, r]
      rw [mapF_pure _ Post.enc (fun c => optV _root_.id c.slate) ps (fun c _ => by runs [])]
      runs [OutcomeProof.allSome_map]

/-- **The parsed cold start on the full posts.** -/
theorem local_post (h : ColdProof.Laws A.core.cold) {s : ColdProof.Switches F} (tb : ColdProof.Table q.base.params s)
    (ha : ∀ p ∈ ps, p.marks.attached = some a) (hf : ColdProof.Counts (ps.map Post.full)) (t : Past F) :
    ∃ o t', ColdStartSelection.Contract A.core.cold s q.full (ps.map Post.full) (weights A q ps a) o ∧
      localFn A.out [b.enc, q.enc, postsV ps] t =
        .ok (.struct "LocalScores" [("weighted", ColdProof.flts (weights A q ps a)), ("cold_start", o.enc)]) { t with tick := t' } := by
  have w : localFn A.out [b.enc, q.enc, postsV ps] = (do
      let v ← lift (ColdProof.coldStartFn A.core.cold) [ColdProof.scorer, q.enc, postsV ps, ColdProof.flts (weights A q ps a)]
      pure (.struct "LocalScores" [("weighted", ColdProof.flts (weights A q ps a)), ("cold_start", v)])) := by
    unfold localFn OutcomeProof.Src.localScores
    runs []
    rw [mapF_pure _ Post.enc (fun c => .flt (weigh (A.outWith a) q c.view)) ps]
    · runs [ColdProof.flts, Function.comp_def]
      refine after _ fun v => ?_
      runs [ColdProof.flts, Function.comp_def]
    · intro p hp
      have e : (A.outWith a).value q.enc p.view.enc = A.out.value q.enc p.enc := by
        show A.out.value _ (restore a p.view.enc) = _; rw [restore_view (ha p hp)]
      have m : (A.outWith a).multiplicative = A.out.multiplicative := rfl
      have v : p.view.weighted = p.weighted := rfl
      cases x : p.weighted <;> cases y : A.out.multiplicative q.enc <;> runs [x, y, weigh, e, m, v]
  obtain ⟨o, t', run, c⟩ := ColdStartSelection.contract A.core.cold h (q := q.full) tb (ps.map Post.full) (weights A q ps a) (by simp) hf t.tick
  refine ⟨o, t', c, ?_⟩
  have run' : lift (ColdProof.coldStartFn A.core.cold) [ColdProof.scorer, q.enc, postsV ps, ColdProof.flts (weights A q ps a)] t =
      .ok o.enc { t with tick := t' } := OutcomeProof.lift_ok _ _ t (by rw [List.map_map] at run; exact run)
  rw [w]
  show OutcomeProof.M.bind _ _ t = _
  unfold OutcomeProof.M.bind
  rw [run']; rfl

/-- `candidates.first().and_then(|c| c.ranker_vm_rank.clone())` -/
theorem first_post (s : Env F) (h : assoc "candidates" s = some (postsV ps)) :
    OutcomeProof.eval (OutcomeProof.base A.out (OutcomeProof.linked A.out)) (piece% OutcomeProof.Src.score "response" 0) s =
      OutcomeProof.go (optV Attach.enc (ps.head?.bind (·.marks.attached))) s := by
  cases g : ps.head? <;> runs [h, g]

/-- The loop over the reply, with the full posts as the second list. Only their ids are read. -/
theorem merge_post (rows : List (Row F)) (run : Env F → M F (Flow F (Val F))) (s : Env F)
    (one : ∀ (c : Post F) (out : Cand F) (r : Option (Row F)) m n, mapFind c.id m = r.map Row.enc →
      lap "out" (.var "c") run out.enc c.enc (during m n s) =
        go (out.maybe r).enc (during (mapDrop c.id m) (if r.isNone then n + 1 else n) s))
    (cs : List (Post F)) (out : List (Cand F)) (seen : List Nat) (m) (n : Nat)
    (inv : ∀ id : Nat, mapFind id m = (if id ∈ seen then none else lastRow rows id).map Row.enc) :
    ∃ m', loop "out" (.var "c") run ((out.map Cand.enc).zip (cs.map Post.enc)) (during m n s) =
      go ((merge rows seen (((views cs).map Cand.id).zip out)).1.map Cand.enc)
        (during m' (n + (merge rows seen (((views cs).map Cand.id).zip out)).2) s) := by
  induction cs generalizing out seen m n with
  | nil => exact ⟨m, by simp [merge, loop]⟩
  | cons c cs ih => cases out with
    | nil => exact ⟨m, by simp [merge, loop]⟩
    | cons o out =>
      obtain ⟨m', h⟩ := ih out (c.id :: seen) (mapDrop c.id m)
        (if (if c.id ∈ seen then none else lastRow rows c.id).isNone then n + 1 else n) (by
          intro id
          rw [OutcomeProof.find_drop, inv]
          by_cases e : id = c.id
          · simp [e]
          · have : ¬ (id : Int) = c.id := by omega
            simp [e, this])
      refine ⟨m', ?_⟩
      simp only [views, List.map_cons, List.zip_cons_cons, loop, merge]
      rw [one c o _ m n (inv c.id), OutcomeProof.next_go]
      rw [h, OutcomeProof.next_go]
      have i : c.view.id = c.id := rfl
      rw [i]
      cases (if c.id ∈ seen then none else lastRow rows c.id) with
      | some r => rfl
      | none => simp [Cand.maybe, Nat.add_assoc, Nat.add_comm 1]

/-- The variables of `score` once `scored` is made. -/
def aroundPost (out : List (Cand F)) (o : ColdProof.Outcome F) : Env F := [
  ("scored", .list (out.map Cand.enc)), ("slate_contexts", optV .list (slates q (views ps))),
  ("local", .struct "LocalScores" [("weighted", ColdProof.flts (weights A q ps a)), ("cold_start", o.enc)]),
  ("shape", (A.out.shape q.enc).enc), ("candidates", postsV ps), ("query", q.enc), ("self", b.enc)]

theorem locals_post (o : ColdProof.Outcome F) :
    (List.range ps.length).map (fun i => (localOne (A.outWith a) q (views ps) o i ((views ps)[i]?.getD A.out.blank)).enc) =
      (locals (A.outWith a) q (views ps) o).map Cand.enc := by
  have := OutcomeProof.locals_range (A.outWith a) q (views ps) o
  rw [show (views ps).length = ps.length from List.length_map _] at this
  exact this

/-- **The parsed `VMRanker::score` on posts to which Phoenix attached a ranking** computes `scoreM`, as it does for the posts of `OutcomeProof`. -/
theorem score_post (ha : ∀ p ∈ ps, p.marks.attached = some a) (some_ : ps ≠ []) (o : ColdProof.Outcome F) (small : ∀ j r, o.lift = some (j, r) → r < 2 ^ 32)
    (k : Knobs F) (len : o.scores.length = ps.length) (t : Past F) (t' : Nat)
    (run : localFn A.out [b.enc, q.enc, postsV ps] t =
      .ok (.struct "LocalScores" [("weighted", ColdProof.flts (weights A q ps a)), ("cold_start", o.enc)]) { t with tick := t' }) :
    scoreFn A.out [b.enc, q.enc, postsV ps] t =
      ((fun out => .list (out.map fun c => okV c.enc)) <$> scoreM (A.outWith a) b q k (views ps) o) { t with tick := t' } := by
  have first : ps.head?.bind (·.marks.attached) = some a := by
    cases ps with
    | nil => exact absurd rfl some_
    | cons p ps => exact ha p (by simp)
  have first' : (views ps).head?.bind (·.attached) = some a.rows := by
    cases ps with
    | nil => exact absurd rfl some_
    | cons p ps => show p.marks.attached.map (·.rows) = _; rw [ha p (by simp)]; rfl
  unfold scoreFn OutcomeProof.Src.score
  runs []
  show OutcomeProof.M.bind _ _ t = _
  unfold OutcomeProof.M.bind
  rw [run]
  runs [slates_post, OutcomeProof.range_run]
  rw [mapF_pure _ usz (fun i => (localOne (A.outWith a) q (views ps) o i ((views ps)[i]?.getD A.out.blank)).enc) _ ?_, locals_post]
  · refine congrFun ?_ _
    unfold scoreM
    have hlen : (locals (A.outWith a) q (views ps) o).length = ps.length := by simp [locals]
    simp only [first']
    revert hlen
    generalize locals (A.outWith a) q (views ps) o = out
    intro hlen
    runs [↓first_post A ps, first]
    refine after _ fun _ => ?_
    runs []
    rw [mapF_pure _ Row.enc (fun r => .tup [u64 r.id, r.enc]) a.rows (fun r _ => by runs [])]
    obtain ⟨m, hm, inv⟩ := OutcomeProof.map_run a.rows []
    runs [hm]
    generalize hr : OutcomeProof.eval (OutcomeProof.base A.out _) (Rs.blk _) = body
    obtain ⟨m', hl⟩ := merge_post a.rows body (("response", respV a.rows) :: aroundPost A b q ps a out o) (by
      intro c out r m n hm
      rw [← hr]
      cases r with
      | none => runs [lap, during, hm, u64, aroundPost]; rfl
      | some r =>
        runs [lap, during, hm, u64, aroundPost]
        rw [mapF_pure _ (fun x : Val F × Val F × Val F => .struct "HeadContribution" [("head", x.1), ("contribution", x.2.1), ("share", x.2.2)])
          (fun x => .tup [x.1, x.2.1, x.2.2]) r.heads (fun x _ => by runs [])]
        runs [during]
        rfl) ps out [] m 0 (by intro id; simp [inv, mapFind])
    have hd : out.drop ps.length = [] := List.drop_eq_nil_of_le (by omega)
    have hd' : (out.map Cand.enc).drop ps.length = [] := by rw [← List.map_drop, hd]; rfl
    simp only [during, aroundPost, weights, views, List.map_map, Int.natCast_zero, Nat.zero_add] at hl
    unfold finish
    by_cases h0 : 0 < (merge a.rows [] ((views ps).map Cand.id |>.zip out)).2 <;> simp only [views, List.map_map] at h0
    · runs [hl, hd, hd', h0]
      refine after _ fun _ => ?_
      runs [hd, hd']
      rw [OutcomeProof.mapF_ok _ _ (fun _ => rfl)]
      runs []
    · runs [hl, hd, hd', h0]
      rw [OutcomeProof.mapF_ok _ _ (fun _ => rfl)]
      runs []
  · intro i hi
    have h : i < ps.length := by simpa using hi
    have hv : i < (views ps).length := by simpa using h
    rw [show A.out.blank = (A.outWith a).blank from rfl, OutcomeProof.local_list (A.outWith a) q (views ps) o (by simpa using len) i hv]
    have g : (views ps)[i] = ps[i].view := by simp
    have g1 : ps[i].view.negative = ps[i].negative := rfl
    have g2 : ps[i].view.quality = ps[i].quality := rfl
    have g3 : (A.outWith a).blank = A.out.blank := rfl
    rw [g, g3]
    runs [ColdProof.flts, OutcomeProof.index_map, h, len, OutcomeProof.lift_run A.out small]
    cases hs : slates q (views ps) with
    | none => runs [rest_none, g1, g2]
    | some l =>
      have := OutcomeProof.slates_length hs
      rw [List.length_map] at this
      runs [OutcomeProof.index, usz, this, h, rest_some, g1, g2]
end AttachProof
