import OutcomeProof.Facts

/-! `Scorer::run`, `update_all` and `update`, run from their texts. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
variable {F α β : Type} (O : Outside F)

@[outcome] theorem p_begin (vs : List (Val F)) : O.pures "ComponentStats::begin" vs = some (O.helper "ComponentStats::begin" vs) := rfl
@[outcome] theorem p_name (vs : List (Val F)) : O.pures "name" vs = some (O.helper "name" vs) := rfl
@[outcome] theorem p_type (vs : List (Val F)) : O.pures "type_name_of_val" vs = some (O.helper "type_name_of_val" vs) := rfl
@[outcome] theorem p_finish (vs : List (Val F)) : O.pures "finish_with_results" vs = some (O.helper "finish_with_results" vs) := rfl

/-- What `Scorer::run` puts in place of a list of the wrong length. -/
def mismatch (n m : Nat) : List (Val F) :=
  List.replicate n (errV (.ctor "format!" [.str "Scorer length_mismatch expected={} got={}", usz n, usz m]))

/-- **The parsed `Scorer::run`** passes on a list of the right length. For any other it gives one error per candidate. -/
theorem run_run (score : Fn F) (self q st : Val F) (own : ∀ vs, ours (self :: vs) = true) (cs : List (Val F)) (h : Past F) :
    runFn O score [self, q, .list cs, st] h = match score [self, q, .list cs] h with
      | .ok (.list vs) h => .ok (.list (if vs.length = cs.length then vs else mismatch cs.length vs.length)) h
      | .ok _ _ => .stuck "len"
      | .panic h => .panic h
      | .never h => .never h
      | .stuck w => .stuck w := by
  unfold runFn Src.scorerRun
  steps [own]
  show M.bind _ _ h = _
  unfold M.bind
  cases score [self, q, .list cs] h with
  | ok v h' =>
    cases v with
    | list vs =>
      have e : binary O.cold.fm "==" (usz vs.length) (usz cs.length) = some (.bool (decide (vs.length = cs.length))) := by
        simp [binary, usz, Bridge.unify, Int.ofNat_inj]
      show _ = Out.ok (Val.list (if vs.length = cs.length then vs else mismatch cs.length vs.length)) h'
      by_cases g : vs.length = cs.length
      · rw [decide_eq_true g] at e
        rw [ite_eq_left g]
        steps [e]; rfl
      · rw [decide_eq_false g] at e
        rw [ite_eq_right g]
        steps [e]
        simp only [usz, Int.toNat_natCast, next_go]
        steps [mismatch]
        rfl
    | _ => rfl
  | _ => rfl

/-! ## Writing back -/

def written {A X : Type} (g : A → X → A) (a : A) : Except (Val F) X → A
  | .ok x => g a x
  | .error _ => a

/-- **The parsed `update_all`**: each candidate is updated from the result at its place, and is left alone if that is an error. -/
theorem update_all_run {A X : Type} (enc : A → Val F) (enc' : X → Val F) (update : Fn F) (g : A → X → A) (self : Val F)
    (hu : ∀ a x, update [self, enc a, enc' x] = pure (enc (g a x)))
    (cs : List A) (rs : List (Except (Val F) X)) :
    updateAllFn O update [self, .list (cs.map enc), .list (rs.map (result enc'))] =
      pure (.list ((List.zipWith (written g) cs rs ++ cs.drop rs.length).map enc)) := by
  unfold updateAllFn Src.updateAll
  steps []
  generalize hr : eval (base O _) (Rs.blk _) = run
  have hl := loop_pure "candidate" (.var "scored") run enc (result enc') (written g)
    [("scored", .list (rs.map (result enc'))), ("candidates", .list (cs.map enc)), ("self", self)] (by
      intro c r
      rw [← hr]
      cases r with
      | error m => steps [lap, result, written]
      | ok x => steps [lap, result, hu, written]) cs rs
  steps [hl]

/-- `VMRanker::update`: the seven fields that it copies. -/
def Cand.keep (c x : Cand F) : Cand F :=
  { c with weighted := x.weighted, score := x.score, lift := x.lift, negative := x.negative, quality := x.quality, slate := x.slate, heads := x.heads }

/-- **The parsed `VMRanker::update`** copies those fields and nothing else. In particular the id stays. -/
theorem update_run (self : Val F) (c x : Cand F) : updateFn O Src.update [self, c.enc, x.enc] = pure (c.keep x).enc := by
  unfold updateFn Src.update
  steps [s_score, s_lift, s_slate]
  rfl

theorem enable_run (b : Built) (q : Req F) {on : Bool} (h : assoc "EnableRanking" q.base.params = some (.bool on)) :
    callFn (base O []) Src.enable [b.enc, q.enc] = pure (.bool on) := by
  unfold Src.enable
  steps [param, h]

/-! ## The other scorers -/

theorem get_set {n g : String} {v c c' : Val F} (h : setField n v c = some c') (d : n ≠ g) : fieldOf g c' = fieldOf g c := by
  cases c with
  | struct m fs =>
    simp only [setField, Option.map_eq_some_iff] at h
    obtain ⟨fs', h, rfl⟩ := h
    simp only [fieldOf]
    induction fs generalizing fs' with
    | nil => simp [setAssoc] at h
    | cons p fs ih =>
      obtain ⟨k, w⟩ := p
      simp only [setAssoc] at h
      split at h
      · rename_i e; subst e; cases h; simp [assoc, d]
      · cases a : setAssoc n v fs with
        | none => rw [a] at h; cases h
        | some r => rw [a] at h; cases h; simp only [assoc]; split <;> first | rfl | exact ih _ a
  | _ => cases h

/-- `candidate.f = scored.f;` for each field, in order. -/
def copies : List String → Rs
  | [] => .nil
  | f :: fs => .cons (.semi (.assign (.field (.var "candidate") f) (.field (.var "scored") f))) (copies fs)
def copier (fs : List String) : Rs := .fn "update"
  (.cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "candidate") (.addrMut (.ty "PostCandidate" .nil)))
    (.cons (.param (.var "scored") (.ty "PostCandidate" .nil)) .nil))) (.tup .nil) (.blk (copies fs))

/-- **The `update` of every scorer of the pipeline is a list of copied fields.** The kernel compares the parsed texts. -/
theorem updates_copy :
    Src.update = copier ["weighted_score", "score", "cold_start_lift_to_rank", "negative_sentiment", "video_quality", "slate_context", "top_heads"] ∧
    Src.phoenixUpdate = copier ["phoenix_scores", "backbone_scores", "served_slate_context", "prediction_request_id", "last_scored_at_ms",
      "reranker_head_tag", "page_decode_slot", "page_decode_prob", "ranker_vm_rank"] ∧
    Src.immersiveUpdate = copier ["immersive_scores"] ∧ Src.decodeUpdate = copier ["score"] ∧
    Src.exploreUpdate = copier ["score", "page_rl_exploration_prob"] := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem need_ok {w : String} {o : Option α} {f : α → M F β} {h h' : Past F} {b : β} (e : (need w o >>= f) h = .ok b h') :
    ∃ a, o = some a ∧ f a h = .ok b h' := by
  cases o with
  | none => cases e
  | some a => exact ⟨a, rfl, e⟩

/-- The variables of an `update`. -/
def pair (self c x : Val F) : Env F := [("scored", x), ("candidate", c), ("self", self)]

theorem copy_run (f : String) (hf : f ≠ "await") (self c x : Val F) :
    eval (base O []) (.semi (.assign (.field (.var "candidate") f) (.field (.var "scored") f))) (pair self c x) =
      need f (fieldOf f x) >>= fun v => need f (setField f v c) >>= fun c => go (.tup []) (pair self c x) := by
  unfold pair
  steps [hf]
  refine after _ fun v => ?_
  steps []
  refine after _ fun c => ?_
  steps []

theorem copies_keep (g : String) (self x c' : Val F) (h' : Past F) (fs : List String) (d : g ∉ fs) (w : "await" ∉ fs) (T : Tasks F) (c c0 : Val F)
    (h : Past F) (run : last "candidate" (within (pair self c0 x) (seq (base O []) (copies fs) T (pair self c x))) h = .ok c' h') :
    fieldOf g c' = fieldOf g c ∧ h' = h := by
  induction fs generalizing c h with
  | nil =>
    have e : last "candidate" (within (pair self c0 x) (seq (base O []) (copies []) T (pair self c x))) = pure c := by
      unfold copies pair; steps []
    rw [e] at run
    cases run; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    simp only [List.mem_cons, not_or] at d w
    have e : last "candidate" (within (pair self c0 x) (seq (base O []) (copies (f :: fs)) T (pair self c x))) =
        need f (fieldOf f x) >>= fun v => need f (setField f v c) >>= fun c =>
          last "candidate" (within (pair self c0 x) (seq (base O []) (copies fs) T (pair self c x))) := by
      cases fs with
      | nil =>
        show last _ (within _ (eval _ _ _)) = _
        rw [copy_run O f (fun e => w.1 e.symm), within_bind, last_bind]
        refine after _ fun v => ?_
        rw [within_bind, last_bind]
        refine after _ fun c => ?_
        unfold copies pair; steps []
      | cons f' fs =>
        show last _ (within _ (next (eval _ _ _) _)) = _
        rw [copy_run O f (fun e => w.1 e.symm), next_bind, within_bind, last_bind]
        refine after _ fun v => ?_
        rw [next_bind, within_bind, last_bind]
        exact after _ fun c => rfl
    rw [e] at run
    obtain ⟨v, -, run⟩ := need_ok run
    obtain ⟨c1, s, run⟩ := need_ok run
    obtain ⟨a, b⟩ := ih d.2 w.2 c1 h run
    exact ⟨a.trans (get_set s fun e => d.1 e.symm), b⟩

/-- A field that is not in the list is the same afterwards. -/
theorem copier_keeps (fs : List String) (g : String) (d : g ∉ fs) (w : "await" ∉ fs) (self c x : Val F) {h h' : Past F} {c' : Val F}
    (run : updateFn O (copier fs) [self, c, x] h = .ok c' h') : fieldOf g c' = fieldOf g c ∧ h' = h :=
  copies_keep O g self x c' h' fs d w [] c c h run

end OutcomeProof
