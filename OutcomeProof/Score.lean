import OutcomeProof.Parts
import OutcomeProof.Calls

/-! `VMRanker::score`, run from its text. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
variable {F : Type} (O : Outside F)

/-! ## Before anyone is asked -/

theorem sends_run (s : Shape) : callFn (base O []) Src.sendsTopics [s.enc] = pure (.bool s.topics) ∧
    callFn (base O []) Src.sendsHistory [s.enc] = pure (.bool s.history) ∧
    callFn (base O []) Src.sendsLabels [s.enc] = pure (.bool s.labels) := by
  unfold Src.sendsTopics Src.sendsHistory Src.sendsLabels
  refine ⟨?_, ?_, ?_⟩ <;> steps [Shape.enc]

theorem lift_run {o : ColdProof.Outcome F} (small : ∀ j r, o.lift = some (j, r) → r < 2 ^ 32) (i : Nat) :
    lift (ColdProof.liftToRankFn O.cold) [o.enc, usz i] = pure (optV (fun n : Nat => .int .u32 (n : Int)) (liftOf o i)) := by
  funext t
  refine (lift_ok _ _ t (ColdStartSelection.lift_answers O.cold o i t.tick small)).trans ?_
  unfold liftOf
  cases o.lift.bind _ <;> rfl

/-- The struct that `score` writes for one post, on top of `PostCandidate::default()`. -/
theorem rest_post (fns : List (String × Fn F)) (a s : F) (l : Option Nat) (n : Bool) (v : Val F) (c : Option (Val F)) :
    rest (base O fns) "PostCandidate" [("weighted_score", .some (.flt a)), ("score", .some (.flt s)),
      ("cold_start_lift_to_rank", optV (fun n : Nat => .int .u32 (n : Int)) l), ("negative_sentiment", .bool n), ("video_quality", v),
      ("slate_context", optV _root_.id c)] =
    some { O.blank with weighted := some a, score := some s, lift := l, negative := n, quality := v, slate := c }.enc := by
  have a' := s_weighted O.blank (some a)
  simp only [rest, ite_true, List.foldlM_cons, List.foldlM_nil, base_blank]
  rw [show (Val.some (.flt a) : Val F) = optV .flt (some a) from rfl, show (Val.some (.flt s) : Val F) = optV .flt (some s) from rfl]
  simp only [s_weighted, s_score, s_lift, s_negative, s_quality, s_slate, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem index_map {A : Type} (e : A → Val F) (l : List A) (i : Nat) (h : i < l.length) :
    index (.list (l.map e)) (usz i) = pure (e l[i]) := by
  simp [index, usz, h]

theorem slates_length {q : Req F} {cs : List (Cand F)} {l : List (Val F)} (h : slates q cs = some l) : l.length = cs.length := by
  have g : ∀ (f : Cand F → Option (Val F)) l, cs.mapM f = some l → l.length = cs.length := by
    intro f
    clear h
    induction cs with
    | nil => intro l h; simp at h; simp [h]
    | cons c cs ih =>
      intro l h
      rw [List.mapM_cons] at h
      cases a : f c <;> simp only [a, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      cases b : cs.mapM f <;> simp only [b, Option.bind_some, Option.bind_none, reduceCtorEq, Option.pure_def, Option.some.injEq] at h
      subst h
      simp [ih _ b]
  unfold slates at h
  cases a : cs.mapM fun c : Cand F => c.served with
  | some l' => rw [a] at h; cases h; exact g _ _ a
  | none =>
    rw [a] at h
    cases b : q.reuses <;> simp [b] at h
    exact g _ _ h

theorem rest_none (fns : List (String × Fn F)) (a s : F) (l : Option Nat) (n : Bool) (v : Val F) :
    rest (base O fns) "PostCandidate" [("weighted_score", .some (.flt a)), ("score", .some (.flt s)),
      ("cold_start_lift_to_rank", optV (fun n : Nat => .int .u32 (n : Int)) l), ("negative_sentiment", .bool n), ("video_quality", v),
      ("slate_context", .none)] =
    some { O.blank with weighted := some a, score := some s, lift := l, negative := n, quality := v, slate := none }.enc :=
  rest_post O fns a s l n v none

theorem rest_some (fns : List (String × Fn F)) (a s : F) (l : Option Nat) (n : Bool) (v c : Val F) :
    rest (base O fns) "PostCandidate" [("weighted_score", .some (.flt a)), ("score", .some (.flt s)),
      ("cold_start_lift_to_rank", optV (fun n : Nat => .int .u32 (n : Int)) l), ("negative_sentiment", .bool n), ("video_quality", v),
      ("slate_context", .some c)] =
    some { O.blank with weighted := some a, score := some s, lift := l, negative := n, quality := v, slate := some c }.enc :=
  rest_post O fns a s l n v (some c)

theorem range_run (n : Nat) : (need "range" (ints (.int .lit 0) (usz n)) : M F (Val F)) = pure (.list ((List.range n).map usz)) := by
  simp only [ints, usz, need, Int.toNat_natCast, Int.toNat_zero, Nat.sub_zero, Nat.zero_add]; rfl

theorem locals_range (q : Req F) (cs : List (Cand F)) (o : ColdProof.Outcome F) :
    (List.range cs.length).map (fun i => (localOne O q cs o i (cs[i]?.getD O.blank)).enc) = (locals O q cs o).map Cand.enc := by
  refine List.ext_getElem (by simp [locals]) fun i h _ => ?_
  have h : i < cs.length := by simpa using h
  simp [locals, h]

/-! ## The map of the reply -/

theorem lastRow_cons (r : Row F) (rows : List (Row F)) (id : Nat) :
    lastRow (r :: rows) id = (lastRow rows id).or (if r.id = id then some r else none) := by
  unfold lastRow
  rw [List.reverse_cons, List.find?_append]
  by_cases h : r.id = id <;> simp [h]

theorem find_drop (k : Int) (id : Int) (m : List (Val F × Val F)) :
    mapFind id (mapDrop k m) = if id = k then none else mapFind id m := by
  induction m with
  | nil => simp [mapDrop, mapFind]
  | cons p m ih =>
    obtain ⟨v, w⟩ := p
    cases v with
    | int t a =>
      simp only [mapDrop, mapFind]
      by_cases h : a = k
      · by_cases g : id = k
        · have e : mapFind k (mapDrop k m) = none := by have := ih; rw [g] at this; simpa using this
          simp [h, g, e]
        · have : ¬ k = id := fun e => g e.symm
          simp [h, g, ih, this]
      · by_cases g : id = k
        · subst g; simp [h, mapFind, ih]
        · simp only [h, ite_false, mapFind, ih, g]
    | _ => simp only [mapDrop, mapFind, ih]

/-- The map that `collect` builds from the rows: the last row of each id. -/
theorem map_run (rows : List (Row F)) (m : List (Val F × Val F)) :
    ∃ m', mapFrom (rows.map fun r => .tup [u64 r.id, r.enc]) m = some m' ∧
      ∀ id : Nat, mapFind id m' = ((lastRow rows id).map Row.enc).or (mapFind id m) := by
  induction rows generalizing m with
  | nil => exact ⟨m, rfl, fun _ => rfl⟩
  | cons r rows ih =>
    obtain ⟨m', a, b⟩ := ih ((u64 r.id, r.enc) :: mapDrop r.id m)
    refine ⟨m', a, fun id => ?_⟩
    rw [b, lastRow_cons]
    cases lastRow rows id with
    | some _ => rfl
    | none =>
      simp only [Option.map_none, Option.none_or, u64, mapFind, find_drop]
      by_cases h : r.id = id
      · simp [h]
      · have h' : ¬ (r.id : Int) = id := by omega
        have h'' : ¬ (id : Int) = r.id := by omega
        simp [h, h', h'']

/-- The variables while the reply is merged. -/
def during (m : List (Val F × Val F)) (n : Nat) (s : Env F) : Env F := ("missing", .int .lit (n : Int)) :: ("returned", .map m) :: s

/-- One post of the merge. -/
def Cand.maybe (c : Cand F) : Option (Row F) → Cand F
  | some r => c.take r
  | none => c

/-- **The loop over the reply** is `merge`, if one round does what it should. -/
theorem merge_run (rows : List (Row F)) (run : Env F → M F (Flow F (Val F))) (s : Env F)
    (one : ∀ (c out : Cand F) (r : Option (Row F)) m n, mapFind c.id m = r.map Row.enc →
      lap "out" (.var "c") run out.enc c.enc (during m n s) =
        go (out.maybe r).enc (during (mapDrop c.id m) (if r.isNone then n + 1 else n) s))
    (cs out : List (Cand F)) (seen : List Nat) (m) (n : Nat)
    (inv : ∀ id : Nat, mapFind id m = (if id ∈ seen then none else lastRow rows id).map Row.enc) :
    ∃ m', loop "out" (.var "c") run ((out.map Cand.enc).zip (cs.map Cand.enc)) (during m n s) =
      go ((merge rows seen ((cs.map Cand.id).zip out)).1.map Cand.enc)
        (during m' (n + (merge rows seen ((cs.map Cand.id).zip out)).2) s) := by
  induction cs generalizing out seen m n with
  | nil => exact ⟨m, by simp [merge, loop]⟩
  | cons c cs ih => cases out with
    | nil => exact ⟨m, by simp [merge, loop]⟩
    | cons o out =>
      obtain ⟨m', h⟩ := ih out (c.id :: seen) (mapDrop c.id m)
        (if (if c.id ∈ seen then none else lastRow rows c.id).isNone then n + 1 else n) (by
          intro id
          rw [find_drop, inv]
          by_cases e : id = c.id
          · simp [e]
          · have : ¬ (id : Int) = c.id := by omega
            simp [e, this])
      refine ⟨m', ?_⟩
      simp only [List.map_cons, List.zip_cons_cons, loop, merge]
      rw [one c o _ m n (inv c.id), next_go]
      rw [h, next_go]
      cases (if c.id ∈ seen then none else lastRow rows c.id) with
      | some r => rfl
      | none => simp [Cand.maybe, Nat.add_assoc, Nat.add_comm 1]

theorem mapF_ok (out : List (Cand F)) (f : Fn F) (h : ∀ v, f [v] = pure (okV v)) :
    mapF f (out.map Cand.enc) = pure (out.map fun c => okV c.enc) := mapF_pure f Cand.enc _ out fun _ _ => h _

/-- The variables of `score` once `scored` is made. -/
def around (b : Built) (q : Req F) (cs out : List (Cand F)) (o : ColdProof.Outcome F) : Env F := [
  ("scored", .list (out.map Cand.enc)), ("slate_contexts", optV .list (slates q cs)),
  ("local", .struct "LocalScores" [("weighted", ColdProof.flts (cs.map (weigh O q))), ("cold_start", o.enc)]),
  ("shape", (O.shape q.enc).enc), ("candidates", .list (cs.map Cand.enc)), ("query", q.enc), ("self", b.enc)]

/-! ## The parts of the text -/

section
variable (b : Built) (q : Req F) (cs : List (Cand F))

@[outcome] theorem k_local : assoc "local_scores" (linked O) = some (localFn O) := rfl
@[outcome] theorem k_slates : assoc "slate_contexts" (linked O) = some (slatesFn O) := rfl
@[outcome] theorem k_reuses : assoc "reuses_cached_scores" (linked O) = some (reusesFn O) := rfl
@[outcome] theorem k_lift : assoc "lift_to_rank" (linked O) = some (lift (ColdProof.liftToRankFn O.cold)) := rfl
@[outcome] theorem k_topics : assoc "sends_post_topics" (linked O) = some (callFn (base O []) Src.sendsTopics) := rfl
@[outcome] theorem k_history : assoc "sends_dpp_history" (linked O) = some (callFn (base O []) Src.sendsHistory) := rfl
@[outcome] theorem k_labels : assoc "sends_engagement_ineligible" (linked O) = some (callFn (base O []) Src.sendsLabels) := rfl
@[outcome] theorem k_rank : assoc "rank" (linked O) = some (rankFn O) := rfl
@[outcome] theorem k_critic : assoc "rank_with_cached_critic" (linked O) = some (criticFn O) := rfl
theorem k_none {g : String} (h : g ∉ (linked O).map (·.1)) : assoc g (linked O) = none := by
  revert h
  generalize linked O = l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro h
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨n, v⟩ := p
    simp only [assoc]
    simp only [show ¬ n = g from fun e => h.1 e.symm, ite_false, ih h.2]

local macro "absent" : tactic => `(tactic| exact k_none O (by simp [linked]))
@[outcome] theorem k_shape : assoc "RequestShape::from_query" (linked O) = none := by absent
@[outcome] theorem k_vm : assoc "record_ranker_vm_rank" (linked O) = none := by absent
@[outcome] theorem k_ct : assoc "candidate_topics" (linked O) = none := by absent
@[outcome] theorem k_pl : assoc "post_labels" (linked O) = none := by absent
@[outcome] theorem k_union : assoc "union" (linked O) = none := by absent
@[outcome] theorem k_parse : assoc "VMRankerCluster::parse" (linked O) = none := by absent
@[outcome] theorem k_build : assoc "build" (linked O) = none := by absent
@[outcome] theorem k_request : assoc "record_request" (linked O) = none := by absent
@[outcome] theorem k_recent : assoc "has_recent_served_response" (linked O) = none := by absent
@[outcome] theorem k_stale : assoc "record_dpp_history_stale_cached" (linked O) = none := by absent
@[outcome] theorem k_fallback : assoc "record_fallback" (linked O) = none := by absent

/-- `candidates.first().and_then(|c| c.ranker_vm_rank.clone())` -/
theorem first_run (s : Env F) (h : assoc "candidates" s = some (.list (cs.map Cand.enc))) :
    eval (base O (linked O)) (piece% Src.score "response" 0) s =
      go (optV (fun rows => .struct "RankerVmRank" [("response", respV rows)]) (cs.head?.bind (·.attached))) s := by
  cases g : cs.head? <;> steps [h, g]

theorem want_run {k : Knobs F} (r : Reads q.base.params k) (s : Env F) (h : assoc "query" s = some q.enc) :
    eval (base O (linked O)) (piece% Src.score "want_cached_critic") s = go (.bool (wants O q k)) s := by
  cases a : q.reuses <;> cases b : k.rankerVmRank <;> cases c : k.cachedCritic <;>
    steps [h, reuses_run, param, r.rankerVmRank, r.cachedCritic, r.eta, a, b, c, wants]

theorem cached_run {k : Knobs F} (r : Reads q.base.params k) (s : Env F) (req : Val F) (h : assoc "query" s = some q.enc) (h1 : assoc "self" s = some b.enc)
    (h2 : assoc "request" s = some req) (h3 : assoc "cluster" s = some (clusterV O k))
    (h4 : assoc "want_cached_critic" s = some (.bool (wants O q k))) :
    eval (base O (linked O)) (piece% Src.score "cached_resp") s = cachedM O b q k req >>= fun r => go (optV respV r) s := by
  unfold cachedM
  cases w : wants O q k with
  | false => steps [h4, w]
  | true => cases p : b.phoenix <;> rcases e : q.blob with _ | _ | ⟨x, l⟩ <;> steps [h, h1, h2, h3, h4, w, p, e, critic_run O b q r] <;> ends

theorem stale_run (s : Env F) (h : assoc "query" s = some q.enc) (h2 : assoc "shape" s = some (O.shape q.enc).enc) :
    eval (base O (linked O)) (if% Src.score "has_recent_served_response") s = staleM O q >>= fun _ => go (.tup []) s := by
  unfold staleM
  cases a : (O.shape q.enc).history <;> cases c : q.hasCached <;> steps [h, h2, sends_run, a, c]
  refine after _ fun r => ?_
  cases r <;> steps [h, h2] <;> ends

theorem topics_run (s : Env F) (ws : Val F) (h : assoc "query" s = some q.enc) (h1 : assoc "self" s = some b.enc)
    (h2 : assoc "shape" s = some (O.shape q.enc).enc) (h3 : assoc "candidates" s = some (.list (cs.map Cand.enc)))
    (h4 : (assoc "local" s).bind (fieldOf "weighted") = some ws) :
    alone (eval (base O (linked O)) (piece% Src.score "topics" 1) s) = topicsM O b q cs ws := by
  cases hl : assoc "local" s with
  | none => rw [hl] at h4; cases h4
  | some l =>
    rw [hl] at h4
    unfold topicsM
    cases ht : (O.shape q.enc).topics <;> steps [h, h1, h2, h3, hl, show fieldOf "weighted" l = some ws from h4, sends_run, ht] <;> ends

theorem labels_run (s : Env F) (ws : Val F) (h : assoc "query" s = some q.enc) (h1 : assoc "self" s = some b.enc)
    (h2 : assoc "shape" s = some (O.shape q.enc).enc) (h3 : assoc "candidates" s = some (.list (cs.map Cand.enc)))
    (h4 : (assoc "local" s).bind (fieldOf "weighted") = some ws) :
    alone (eval (base O (linked O)) (piece% Src.score "labels" 1) s) = (fun l => .list (l.map Label.enc)) <$> labelsM O b q cs ws := by
  cases hl : assoc "local" s with
  | none => rw [hl] at h4; cases h4
  | some l =>
    rw [hl] at h4
    unfold labelsM
    cases ht : (O.shape q.enc).labels <;> steps [h, h1, h2, h3, hl, show fieldOf "weighted" l = some ws from h4, sends_run, ht] <;> ends

theorem both_run {α : Type} (a : M F (Val F)) (m : M F α) (e : α → Val F) :
    both a (e <$> m) = (fun p => .tup [p.1, e p.2]) <$> joined a m := by
  funext h
  show both a (M.bind m fun x => M.pure (e x)) h = M.bind (joined a m) (fun p => M.pure (.tup [p.1, e p.2])) h
  simp only [both, joined, M.bind, M.pure]
  cases a h with
  | ok v h => simp only []; cases m h <;> rfl
  | never h => simp only []; cases m h <;> rfl
  | _ => rfl
end

/-- `(out, l)` of the first loop. -/
def Cand.label (c : Cand F) (l : Label F) : Cand F :=
  { c with negative := c.negative || l.negative, quality := O.union c.quality l.quality }

theorem labelled_eq (out : List (Cand F)) (ls : List (Label F)) :
    labelled O out ls = List.zipWith (Cand.label O) out ls ++ out.drop ls.length := by
  induction out generalizing ls with
  | nil => simp [labelled]
  | cons c out ih => cases ls with
    | nil => rfl
    | cons l ls => simp only [labelled, ih, List.zipWith_cons_cons, List.length_cons, List.drop_succ_cons, List.cons_append]; rfl

theorem local_list (q : Req F) (cs : List (Cand F)) (o : ColdProof.Outcome F)
    (len : o.scores.length = cs.length) (i : Nat) (h : i < cs.length) : (localOne O q cs o i (cs[i]?.getD O.blank)) =
      { O.blank with weighted := some (weigh O q cs[i]), score := some (o.scores[i]'(by omega)), lift := liftOf o i, negative := cs[i].negative
                     quality := cs[i].quality, slate := (slates q cs).bind (·[i]?) } := by
  simp [localOne, h, len]

theorem labelled_map (out : List (Cand F)) (ls : List (Label F)) :
    List.zipWith (fun c l => (Cand.label O c l).enc) out ls ++ (out.map Cand.enc).drop ls.length = (labelled O out ls).map Cand.enc := by
  rw [labelled_eq, List.map_append, List.map_drop, List.map_zipWith]

theorem labelled_length (out : List (Cand F)) (ls : List (Label F)) : (labelled O out ls).length = out.length := by
  rw [labelled_eq, List.length_append, List.length_zipWith, List.length_drop]; omega

/-- From the reply to the end of `score`. -/
local macro "merges " rows:term:max out:term:max len:term:max F:ident O:ident b:ident q:ident cs:ident o:ident : tactic => `(tactic| (
  rw [mapF_pure _ Row.enc (fun r => .tup [u64 r.id, r.enc]) $rows (fun r _ => by steps [])]
  obtain ⟨m, hm, inv⟩ := map_run $rows []
  steps [hm]
  generalize hr : eval (base O _) (Rs.blk _) = run
  obtain ⟨m', hl⟩ := merge_run $rows run (("response", respV $rows) :: around $O $b $q $cs $out $o) (by
    intro c out r m n hm
    rw [← hr]
    cases r with
    | none => steps [lap, during, hm, u64, around]; rfl
    | some r =>
      steps [lap, during, hm, u64, around]
      rw [mapF_pure _ (fun x : Val $F × Val $F × Val $F => .struct "HeadContribution" [("head", x.1), ("contribution", x.2.1), ("share", x.2.2)])
        (fun x => .tup [x.1, x.2.1, x.2.2]) r.heads (fun x _ => by steps [])]
      steps [during]
      rfl) $cs $out [] m 0 (by intro id; simp [inv, mapFind])
  have hd : ($out).drop ($cs).length = [] := List.drop_eq_nil_of_le (by rw [$len:term]; exact Nat.le_refl _)
  have hd' : (($out).map Cand.enc).drop ($cs).length = [] := by rw [← List.map_drop, hd]; rfl
  simp only [during, around, Int.natCast_zero, Nat.zero_add] at hl
  unfold finish
  by_cases h0 : 0 < (merge $rows [] (($cs).map Cand.id |>.zip $out)).2
  · steps [hl, hd, hd', h0]
    refine after _ fun _ => ?_
    steps [hd, hd']
    rw [mapF_ok _ _ (fun _ => rfl)]
    steps []
  · steps [hl, hd, hd', h0]
    rw [mapF_ok _ _ (fun _ => rfl)]
    steps []))

theorem score_rest (b : Built) (q : Req F) (cs : List (Cand F)) (o : ColdProof.Outcome F) (small : ∀ j r, o.lift = some (j, r) → r < 2 ^ 32)
    {k : Knobs F} (r : Reads q.base.params k)
    (len : o.scores.length = cs.length) (t : Past F) (t' : Nat)
    (run : localFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
      .ok (.struct "LocalScores" [("weighted", ColdProof.flts (cs.map (weigh O q))), ("cold_start", o.enc)]) { t with tick := t' }) :
    scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
      ((fun out => .list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o) { t with tick := t' } := by
  unfold scoreFn Src.score
  steps []
  show M.bind _ _ t = _
  unfold M.bind
  rw [run]
  steps [slates_run, range_run]
  rw [mapF_pure _ usz (fun i => (localOne O q cs o i (cs[i]?.getD O.blank)).enc) _ ?_, locals_range]
  · refine congrFun ?_ _
    unfold scoreM
    have hlen : (locals O q cs o).length = cs.length := by simp [locals]
    revert hlen
    generalize locals O q cs o = out
    intro hlen
    cases h : cs.head?.bind (·.attached) with
    | some rows =>
      steps [↓first_run O cs, h]
      refine after _ fun _ => ?_
      steps []
      merges rows out hlen F O b q cs o
    | none =>
      unfold askM
      steps [↓first_run O cs, h, ↓topics_run O b q cs _ (ColdProof.flts (cs.map (weigh O q))),
        ↓labels_run O b q cs _ (ColdProof.flts (cs.map (weigh O q))), both_run, assoc]
      refine after _ fun p => ?_
      steps []
      generalize hr : eval (base O _) (Rs.blk _) = run
      have hl := loop_pure "out" (.var "labels") run Cand.enc Label.enc (Cand.label O) (("labels", .list (p.2.map Label.enc)) :: ("topics", p.1) ::
        around O b q cs out o) (by intro c l; rw [← hr]; steps [lap, around]; rfl) out p.2
      simp only [around] at hl
      have hlen' : (labelled O out p.2).length = cs.length := by rw [labelled_length, hlen]
      steps [hl, param, r.cluster, labelled_map]
      refine after _ fun req => ?_
      steps [param, r.cluster]
      refine after _ fun _ => ?_
      steps [↓stale_run O q, assoc]
      refine after _ fun _ => ?_
      steps [↓want_run O q r, ↓cached_run O b q r _ req, assoc]
      unfold replyM
      steps []
      refine after _ fun c => ?_
      cases c with
      | some rows =>
        steps [answerM]
        merges rows (labelled O out p.2) hlen' F O b q cs o
      | none =>
        steps [rank_run O b q r]
        refine after _ fun a => ?_
        cases a with
        | ok rows =>
          steps [answerM, result]
          merges rows (labelled O out p.2) hlen' F O b q cs o
        | error e =>
          steps [answerM, result]
          refine after _ fun _ => ?_
          steps []
          rw [mapF_ok _ _ (fun _ => rfl)]
          steps []
  · intro i hi
    have h : i < cs.length := by simpa using hi
    rw [local_list O q cs o len i h]
    steps [ColdProof.flts, index_map, h, len, lift_run O small]
    cases hs : slates q cs with
    | none => steps [rest_none]
    | some l =>
      have := slates_length hs
      steps [index, usz, this, h, rest_some]

/-- **The parsed `VMRanker::score` computes `scoreM`.** For every outside, every query, every list and every history of calls. `o` is what
the parsed cold start answered, with all that `ColdStartSelection.Contract` says about it. -/
theorem score_run (h : ColdProof.Laws O.cold) (b : Built) (q : Req F) {p : ColdProof.Switches F} (tb : ColdProof.Table q.base.params p)
    {k : Knobs F} (r : Reads q.base.params k) (cs : List (Cand F)) (hf : ColdProof.Counts (cs.map Cand.full)) (t : Past F) :
    ∃ o t', ColdStartSelection.Contract O.cold p q.full (cs.map Cand.full) (cs.map (weigh O q)) o ∧
      scoreFn O [b.enc, q.enc, .list (cs.map Cand.enc)] t =
        ((fun out => .list (out.map fun c => okV c.enc)) <$> scoreM O b q k cs o) { t with tick := t' } := by
  obtain ⟨o, t', c, run⟩ := local_run O h b q tb cs hf t
  exact ⟨o, t', c, score_rest O b q cs o (ColdStartSelection.rank_small O.cold (q := q.full) tb c) r (by simpa using c.length) t t' run⟩
end OutcomeProof
