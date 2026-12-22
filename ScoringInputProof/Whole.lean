import ScoringInputProof.Finish

/-! `compute_or_fallback` and `compute` as whole functions, for every `Host`. -/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}
local notation "body" => computeOrFallback

/-- The last part of `Scoring.vmCompute`: `inputs` are the prepared candidates, `re` is what
debias returned, `score` is the value model and `head` is `top_heads` for one post. -/
def finish (W : Bridge.Weights α) (r : Req α) (score : List (Cand α) → ForYou.Scoring.Out α)
    (head : Cand α → List (String × α × α)) (inputs : List (Cand α)) (re : Option (List (Cand α))) : ForYou.Scoring.VmOut α :=
  if cached W inputs && !r.include_top_heads then ⟨score inputs, false, none⟩ else
    let heads := if r.include_top_heads then some ((re.getD inputs).map head) else none
    if cached W inputs || re.isNone then ⟨score inputs, false, heads⟩ else ⟨score (re.getD inputs), true, heads⟩

/-- What the parsed code prepares: `Scoring.vmInputs` for the posts of the request. -/
def prepared (W : Bridge.Weights α) (x : Bool) (rules : Option (Nat → α)) (r : Req α) : List (Cand α) :=
  ForYou.Scoring.vmInputs (toW W) x rules (r.candidates.map (·.2))

theorem call_ok {G : Ctx α} {self n : String} {ps rt b : Bridge.Rs} {vs : List (Val α)} {e s : Env α} {v : Val α}
    {outs : List (Option (Val α))} (hb : strict false b = true) (hf : frame ps vs = some e)
    (he : eval G b e.reverse = .ok v s ∨ eval G b e.reverse = .ret v s) (ho : finals ps s.reverse = some outs) :
    callFn G self (.fn n ps rt b) vs = .ok (named self v, outs) := by
  rcases he with he | he <;> simp [callFn, hb, hf, he, ho]

/-- The statements of the parsed body, in order. -/
def listed : Bridge.Rs :=
  .cons (.letS (.var "params") .nil (rhs (stmt 0 body)) .nil) <| .cons (.letS (.var "weights") .nil (rhs (stmt 1 body)) .nil) <|
  .cons (.letS (.var "ctx") .nil (rhs (stmt 2 body)) .nil) <| .cons (stmt 3 body) <|
  .cons (.letS (.bindMut "inputs") .nil (rhs (stmt 4 body)) .nil) <| .cons (stmt 5 body) <| .cons (stmt 6 body) <|
  .cons (stmt 7 body) <| .cons (.letS (.var "raw") .nil (rhs (stmt 8 body)) .nil) <| .cons (stmt 9 body) <|
  .cons (.letS (.var "cached_weighted") .nil (rhs (stmt 10 body)) .nil) <| .cons (.letS (.var "stage") .nil (rhs (stmt 11 body)) .nil) <|
  .cons (stmt 12 body) <| .cons (stmt 13 body) <| .cons (.letS (.var "recentered") .nil (rhs (stmt 14 body)) .nil) <|
  .cons (.letS (.var "scored_inputs") .nil (rhs (stmt 15 body)) .nil) <| .cons (.letS (.var "top_heads") .nil (rhs (stmt 16 body)) .nil) <|
  .cons (stmt 17 body) <| .cons (.letS (.var "debiased") .nil (rhs (stmt 18 body)) .nil) <| .cons (stmt 19 body) .nil

theorem last_step (G : Ctx α) (a : Bridge.Rs) (s : Env α) (ha : isLet a = false) : stmts G (.cons a .nil) s = eval G a s := by
  cases a <;> first | (simp [isLet] at ha; done) | simp [stmts]

/-- The parsed body as a list, from the parameters to the returned value. -/
theorem listed_eq (h : Reads fm m) (H : Host α) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (W : Bridge.Weights α) (D : Val α) (on : Bool) (hv : List (String × α × α) → Val α)
    (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (W.enc, [none, none]))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32)
    (c : ForYou.Scoring.Ctx α) (hc : c = ForYou.Scoring.scoringContext p r.topic r.viewer_id (r.now H.clock) r.following)
    (cs : List (Cand α)) (hcs : cs = prepared W x (if on then some H.rules else none) r)
    (score : List (Cand α) → ForYou.Scoring.Out α) (head : Cand α → List (String × α × α))
    (hs : ∀ l, l = cs ∨ (some l = H.debias ∧ cached W cs = false) → H.scores [W.enc, ctxV c, candsV l] = .ok (scoreV (score l), [none, none, none]))
    (hh : ∀ c, H.heads [W.enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    ∃ s : Env α, s.drop (s.length - 4) = [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val (reqV r))] ∧
      (stmts (entryCtx fm H) listed [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val (reqV r))] =
        .ok (.ctor "Ok" [outputV hv (finish W r score head cs H.debias)]) s ∨
      stmts (entryCtx fm H) listed [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val (reqV r))] =
        .ret (.ctor "Ok" [outputV hv (finish W r score head cs H.debias)]) s) := by
  have e2 := context_eq h ht r H.clock hid hnow
  have e4 := candidates_eq h ht r W (by omega)
  rw [← hc] at e2
  obtain ⟨rf, er, hr⟩ : ∃ rf, reqV r = .struct "RankRequest" rf ∧ ReqHas rf r :=
    ⟨_, rfl, by simp [sir], by simp [sir, boolV], by simp [sir, boolV]⟩
  obtain ⟨wf, ew, hW⟩ : ∃ wf, W.enc = .struct "ValueModelWeights" wf ∧ WeightsHas wf W :=
    ⟨_, rfl, by simp [Bridge.Weights.fields, sir, boolV], by simp [Bridge.Weights.fields, sir, boolV],
      by simp [Bridge.Weights.fields, sir], by simp [Bridge.Weights.fields, sir]⟩
  rw [er] at e2 e4 ⊢
  rw [ew] at hw e4 hs hh
  unfold listed
  rw [let_step _ _ _ _ _ _ _ rfl (s0 H rf D on fm t), let_step _ _ _ _ _ _ _ rfl (s1 H D on hr hw),
    let_step _ _ _ _ _ _ _ rfl (s2 H D on c e2), seq_step _ _ _ _ _ _ _ rfl (s3 H D on c hW),
    mut_step _ _ _ _ _ _ _ rfl (s4 H D on c _ e4)]
  generalize h0 : (r.candidates.map fun c => ForYou.Scoring.candInput (toW W) x c.2) = c0
  have l0 : c0.length < 2 ^ 32 := by rw [← h0]; simpa using hl
  obtain ⟨_, e5⟩ := s5 H D on c h hW c0 l0 (t := t) (rf := rf)
  rw [seq_step _ _ _ _ _ _ _ rfl e5]
  generalize h1 : (if Arith.beq W.future_time_5m ForYou.Scoring.zero then c0 else ForYou.Scoring.setFutureCentered c0) = c1
  have l1 : c1.length < 2 ^ 32 := by rw [← h1]; split <;> simpa [ForYou.Scoring.setFutureCentered] using l0
  obtain ⟨_, e6⟩ := s6 H D on c h hW c1 (t := t) (rf := rf)
  rw [seq_step _ _ _ _ _ _ _ rfl e6]
  generalize h2 : (if Arith.beq W.user_video_continuation ForYou.Scoring.zero then c1 else ForYou.Scoring.setUserVideoContinuation c1) = c2
  have l2 : c2.length < 2 ^ 32 := by rw [← h2]; split <;> simpa [ForYou.Scoring.setUserVideoContinuation] using l1
  obtain ⟨_, e7⟩ := s7 H D on c h c2 (by omega) (t := t) (rf := rf) (wf := wf)
  rw [seq_step _ _ _ _ _ _ _ rfl e7]
  have e : (if on then c2.map (ForYou.Scoring.setBonus H.rules) else c2) = cs := by
    rw [hcs, ← h2, ← h1, ← h0]
    simp only [prepared, ForYou.Scoring.vmInputs, List.map_map]
    cases on <;> rfl
  rw [e]
  clear e e5 e6 e7 h0 h1 h2 l0 l1 l2
  obtain ⟨_, e9⟩ := s9 H D on c cs (scoreV (score cs)) (t := t) (rf := rf) (wf := wf) (fm := fm)
  rw [let_step _ _ _ _ _ _ _ rfl (s8 H D on c cs _ (hs cs (.inl rfl))), seq_step _ _ _ _ _ _ _ rfl e9,
    let_step _ _ _ _ _ _ _ rfl (s10 H D on c hW cs _), let_step _ _ _ _ _ _ _ rfl (s11 H D on c cs _ _),
    seq_step _ _ _ _ _ _ _ rfl (s12 H D on c cs _ _)]
  unfold finish
  generalize hk : cached W cs = k at hs
  by_cases q : (k && !r.include_top_heads) = true
  · have q' := q
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at q'
    obtain ⟨rfl, q2⟩ := q'
    rw [ret_step _ _ _ _ _ _ _ rfl (s13_ret H D on c hv hr cs (score cs) q2), ite_eq_left q]
    refine ⟨_, ?_, .inr rfl⟩; rfl
  · have q1 : (k && !r.include_top_heads) = false := by simpa using q
    rw [seq_step _ _ _ _ _ _ _ rfl (s13_go H D on c hr cs _ k q1), ite_eq_right q,
      let_step _ _ _ _ _ _ _ rfl (s14 H D on c cs _ k), let_step _ _ _ _ _ _ _ rfl (s15 H D on c cs _ k),
      let_step _ _ _ _ _ _ _ rfl (s16 H D on c hv hr cs _ k head hh)]
    by_cases z : k = true ∨ H.debias = none
    · have z' : (k || H.debias.isNone) = true := by simpa using z
      rw [ret_step _ _ _ _ _ _ _ rfl (s17_ret H D on c hv cs (score cs) k _ z)]
      simp only [z', ite_true]
      refine ⟨_, ?_, .inr rfl⟩; rfl
    · have z' : (k || H.debias.isNone) = false := by cases k <;> cases hd : H.debias <;> simp [hd] at z ⊢
      obtain ⟨k0, d⟩ : k = false ∧ H.debias.isSome := by cases k <;> cases hd : H.debias <;> simp [hd] at z ⊢
      subst k0
      obtain ⟨l, hd⟩ := Option.isSome_iff_exists.mp d
      have hs' := hs (H.debias.getD cs) (.inr ⟨by rw [hd]; rfl, rfl⟩)
      rw [seq_step _ _ _ _ _ _ _ rfl (s17_go H D on c cs _ _ d), let_step _ _ _ _ _ _ _ rfl (s18 H D on c cs _ _ _ false hs'),
        last_step _ _ _ rfl, s19 H D on c hv cs _ _ false _]
      simp only [z', ite_false, Bool.false_eq_true]
      refine ⟨_, ?_, .inl rfl⟩; rfl

/-- `compute_or_fallback`, when parameters are present. -/
theorem try_eq (h : Reads fm m) (H : Host α) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (W : Bridge.Weights α) (D : Val α) (on : Bool) (hv : List (String × α × α) → Val α)
    (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (W.enc, [none, none]))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32)
    (score : List (Cand α) → ForYou.Scoring.Out α) (head : Cand α → List (String × α × α))
    (hs : ∀ l, l = prepared W x (if on then some H.rules else none) r ∨
        (some l = H.debias ∧ cached W (prepared W x (if on then some H.rules else none) r) = false) →
      H.scores [W.enc, ctxV (ForYou.Scoring.scoringContext p r.topic r.viewer_id (r.now H.clock) r.following), candsV l] =
        .ok (scoreV (score l), [none, none, none]))
    (hh : ∀ c, H.heads [W.enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    tryFn fm H [reqV r, .some (paramsV t), rulesV on, D] = .ok (.ctor "Ok"
      [outputV hv (finish W r score head (prepared W x (if on then some H.rules else none) r) H.debias)], [none, none, none, none]) := by
  obtain ⟨s, d, e⟩ := listed_eq h H ht r W D on hv hw hid hnow hl _ rfl _ rfl score head hs hh
  have shape : ∃ n ps rt, computeOrFallback = .fn n ps rt (.blk listed) ∧ strict false (.blk listed) = true ∧
      frame ps [reqV r, .some (paramsV t), rulesV on, D] = some [("req", .val (reqV r)), ("params", .val (.some (paramsV t))),
        ("author_rules", .val (rulesV on)), ("debias", .val D)] ∧
      finals ps [("req", .val (reqV r)), ("params", .val (.some (paramsV t))),
        ("author_rules", .val (rulesV on)), ("debias", .val D)] = some [none, none, none, none] :=
    ⟨_, _, _, rfl, by decide +kernel, rfl, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2, e3⟩ := shape
  unfold tryFn
  rw [e0]
  have nm : ∀ a, named "Self" (.ctor "Ok" [a] : Val α) = .ctor "Ok" [a] := fun _ => rfl
  rw [← nm]
  refine call_ok (s := [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val (reqV r))])
    e1 e2 ?_ e3
  rcases e with e | e
  · left; simp only [eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, e, Res.pop]
    exact congrArg _ d
  · right; simp only [eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, e, Res.pop]
    exact congrArg _ d

/-- `compute_or_fallback` without parameters. -/
theorem try_missing (fm : FloatModel α) (H : Host α) (r : Req α) (D : Val α) (on : Bool) :
    tryFn fm H [reqV r, .none, rulesV on, D] = .ok (.ctor "Err" [.struct "Fallback"
      [("reason", .str "no_config"), ("detail", .str "")]], [none, none, none, none]) := by
  cases on <;> simp [tryFn, sir, computeOrFallback, entryCtx, enclose, fallbackFn, fallbackNew, rulesV]

/-- `compute`, for any `compute_or_fallback`. The metrics calls have no effect on the result. -/
def computeWith (fm : FloatModel α) (inner : Fn α) : Fn α := callFn { fm := fm, fns :=
  [("record_request", silent 2), ("record_fallback", silent 2), ("compute_or_fallback", inner)] } "Self" Src.compute

def computeFn (fm : FloatModel α) (H : Host α) : Fn α := computeWith fm (tryFn fm H)

theorem compute_off (fm : FloatModel α) (inner : Fn α) (a b c d : Val α) :
    computeWith fm inner [a, b, c, .bool false, d] = .ok (.none, [none, none, none, none, none]) := by
  simp [computeWith, sir, Src.compute, silent, List.replicate]

theorem compute_failed (fm : FloatModel α) (inner : Fn α) (r : Req α) (b c d e : Val α)
    (h : inner [reqV r, b, c, d] = .ok (.ctor "Err" [e], [none, none, none, none])) :
    computeWith fm inner [reqV r, b, c, .bool true, d] = .ok (.none, [none, none, none, none, none]) := by
  obtain ⟨rf, er, hr⟩ : ∃ rf, reqV r = .struct "RankRequest" rf ∧ ReqHas rf r :=
    ⟨_, rfl, by simp [sir], by simp [sir, boolV], by simp [sir, boolV]⟩
  rw [er] at h ⊢
  simp [computeWith, sir, Src.compute, silent, List.replicate, h, hr.viewer]

theorem compute_on (fm : FloatModel α) (inner : Fn α) (a b c d : Val α) (hv : List (String × α × α) → Val α) (o : ForYou.Scoring.VmOut α)
    (e : inner [a, b, c, d] = .ok (.ctor "Ok" [outputV hv o], [none, none, none, none])) :
    computeWith fm inner [a, b, c, .bool true, d] = .ok (.some (outputV hv o), [none, none, none, none, none]) := by
  simp [computeWith, sir, Src.compute, silent, List.replicate, e, outputV]

/-- Without parameters the ranker has no value model. -/
theorem compute_missing (fm : FloatModel α) (H : Host α) (r : Req α) (D : Val α) (on : Bool) :
    computeFn fm H [reqV r, .none, rulesV on, .bool true, D] = .ok (.none, [none, none, none, none, none]) :=
  compute_failed fm _ r _ _ _ _ (try_missing fm H r D on)

/-! ### `served_pre_dpp_scores` -/

def servedFn (fm : FloatModel α) : Fn α := callFn { fm := fm } "Self" servedPreDpp

/-- The scores of the value model, one for each post, when there is an output. -/
theorem served_some (fm : FloatModel α) (q : Val α) (hv : List (String × α × α) → Val α) (o : ForYou.Scoring.VmOut α) :
    servedFn fm [q, .some (outputV hv o)] = .ok (.list (o.scores.map fun s => .some (.flt s)), [none, none]) := by
  have e : ∀ (l : List α) (s : Env α), mapF wrap1 (l.map Val.flt) s = .ok (l.map fun s => .some (.flt s)) s :=
    fun l s => mapF_pure (fun _ => rfl) l
  simp [servedFn, sir, servedPreDpp, outputV, e]

/-- The scores that came with the request, when there is none. -/
theorem served_none (fm : FloatModel α) (r : Req α) :
    servedFn fm [reqV r, .none] = .ok (.list (r.candidates.map fun c => optV .flt c.2.score), [none, none]) := by
  simp [servedFn, sir, servedPreDpp, reqV]
  generalize hf : enclose _ _ = f
  rw [mapF_pure (f := f) (g := fun c : Sent α => optV .flt c.2.score)]
  · simp [sir]
  · intro c; subst hf; simp [enclose, sir, sentV]
end ScoringInputs
