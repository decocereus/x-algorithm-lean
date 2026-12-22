import DecisionProof.Loop
import DecisionProof.Finish

/-!
# `fold_from`, `finish` and `fold_post`

`run_foldPost`: on two compiled lists, the parsed `fold_post` returns `PostRules.evaluate`.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit)
open Visibility (Hydrators Truth Folded Rule foldRules Evaluation Verdict)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

section
variable {W : World} {n : Nat} {q : Req} {b : Bool} {c : Visibility.Ctx} {facts used : BitVec 64} {h : Hydrators}

/-- A compiled list. -/
abbrev listVal (W : World) (rs : List Row) (used : BitVec 64) (h : Hydrators) : Val :=
  policyVal (rs.map (Row.val W)) (rs.map (Row.hot W)) used h

set_option maxHeartbeats 1000000 in
theorem run_foldFrom {rs : List Row} (H : ∀ r ∈ rs, RowOK W (n+3) q b c facts r) {s : Folded}
    {media term : Option Val} (V : StateV s media term) :
    ∃ media' term', StateV (foldRules c (rs.map (·.2.2)) s) media' term' ∧
      call W (n+4) "fold_from" [listVal W rs used h, q.ctx b c.failed, word facts, stateVal s media term] =
        .ok (stateVal (foldRules c (rs.map (·.2.2)) s) media' term') [] := by
  obtain ⟨m, t, V', L⟩ := fold_loop (n := n) (q := q) (b := b) (c := c) (facts := facts) (used := used) (h := h)
    (masks := rs.map (Row.hot W)) rs 0 (by rfl) H s media term V
  refine ⟨m, t, V', ?_⟩
  rw [call_eq _ rfl]
  simp only [foldPat, foldBody, Src.foldFrom, loopEnv, foldEnv] at L
  simp only [de, runs, Src.foldFrom, L]
end

/-! ### Contexts, facts and the first state -/

section
variable (W : World) (n : Nat) (q : Req) (f : Hydrators)
@[runs] theorem run_forPost :
    call W (n+1) "RuleContext::for_post" [q.features, q.candidate f, q.placeVal, q.countriesVal] =
      .ok (q.ctx true f) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.forPost, Req.candidate]; rfl
@[runs] theorem run_forPostAuthor (h : Hydrators) :
    call W (n+2) "RuleContext::for_post_author" [q.features, q.candidate f, hyd h, q.placeVal, q.countriesVal] =
      .ok (q.ctx false (f &&& h)) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.forPostAuthor, Req.candidate]; rfl
@[runs] theorem run_folded : call W (n+1) "Folded::default" [] = .ok (stateVal {} none none) [] := rfl
@[runs] theorem run_facts (v a e p l : Val) (u : BitVec 64) :
    call W (n+1) "compiled::candidate_facts" [v, a, e, p, l, word u] = .ok (word (W.facts v a e p l u)) [] := by
  have : BitVec.ofNat 64 u.toNat = u := by simp
  show Out.ok (word (W.facts v a e p l (BitVec.ofNat 64 u.toNat))) [] = _
  rw [this]
end
theorem start : StateV {} none none := ⟨rfl, rfl, rfl, rfl⟩
@[de] theorem viewer_features (q : Req) : project "viewer" q.features = some q.viewerVal := rfl
@[de] theorem get_viewer (q : Req) : getAt [.str "viewer"] q.features = some q.viewerVal := rfl

section
variable (q : Req) (f : Hydrators)
@[de] theorem asRef_candidate : asRef (q.candidate f) = none := rfl
@[de] theorem get_author : getAt [.str "author"] (q.candidate f) = some q.authorVal := rfl
@[de] theorem get_edges : getAt [.str "edges"] (q.candidate f) = some q.edgesVal := rfl
@[de] theorem get_post : getAt [.str "post"] (q.candidate f) = some q.postVal := rfl
@[de] theorem candidate_author : project "author" (q.candidate f) = some q.authorVal := rfl
@[de] theorem candidate_edges : project "edges" (q.candidate f) = some q.edgesVal := rfl
@[de] theorem candidate_post : project "post" (q.candidate f) = some q.postVal := rfl
end
theorem postOpt_true (q : Req) : q.postOpt true = .ctor "Some" [q.postVal] := rfl
theorem postOpt_false (q : Req) : q.postOpt false = .ctor "None" [] := rfl

/-- The facts of a pass: those of the request, and those of the candidate that the pass uses. -/
def World.passFacts (W : World) (q : Req) (post : Bool) (request used : BitVec 64) : BitVec 64 :=
  request ||| W.facts (optVal ((W.viewerId q.viewerVal).map .nat)) q.authorVal q.edgesVal (q.postOpt post) q.placeVal used

theorem asRef_evaluation {v : Val} {e : Evaluation} (h : readEvaluation v = some e) : asRef v = none := by
  unfold readEvaluation at h
  split at h
  · rfl
  · rfl
  · cases h

/-- `Policy::evaluate_with_request_facts` on any list, in the order in which it is compiled. -/
theorem run_evaluateList {W : World} {n : Nat} {q : Req} {b : Bool} {c : Visibility.Ctx} {rs : List Row}
    {used request : BitVec 64} {h : Hydrators}
    (H : ∀ r ∈ rs, RowOK W (n+3) q b c (W.passFacts q b request used) r) :
    ∃ out, call W (n+5) "Policy::evaluate_with_request_facts" [listVal W rs used h, q.ctx b c.failed, word request] =
        .ok out [] ∧
      readEvaluation out = some (Visibility.finish (foldRules c (rs.map (·.2.2)) {}) c.failed) := by
  obtain ⟨m, t, V, L⟩ := run_foldFrom (used := used) (h := h) H start
  obtain ⟨out, e, r⟩ := run_finish W n V (Visibility.fold_bounded _
    ⟨by simp [Visibility.Sub], by simp [Visibility.Sub], by simp [Visibility.Sub]⟩)
  refine ⟨out, ?_, r⟩
  rw [call_eq _ rfl]
  simp only [World.passFacts] at L
  simp only [de, runs, Src.evaluateWithRequestFacts, word_or, L, e, asRef_evaluation r]

/-- A compiled `PostPolicy`. -/
def postPolicyVal (W : World) (us ps : List Row) (U P : BitVec 64) (hU hP : Hydrators) : Val :=
  .struct "PostPolicy" [("user", listVal W us U hU), ("post", listVal W ps P hP), ("used_facts", word (U ||| P)),
    ("hydrators", hyd (hU ||| hP))]

set_option maxHeartbeats 4000000 in
theorem run_foldPost {W : World} {n : Nat} {q : Req} {c : Visibility.Ctx} {p : Visibility.PostRules} {us ps : List Row}
    {U P request : BitVec 64} {hP : Hydrators}
    (hu : us.map (·.2.2) = Visibility.rank p.user) (hp : ps.map (·.2.2) = Visibility.rank p.post)
    (Hu : ∀ r ∈ us, RowOK W (n+3) q false (c.authorView p.user) (W.passFacts q false request U) r)
    (Hp : ∀ r ∈ ps, RowOK W (n+3) q true c (W.passFacts q true request P) r) :
    ∃ out, call W (n+5) "PostPolicy::fold_post" [postPolicyVal W us ps U P (Visibility.reads p.user) hP, q.features,
        q.candidate c.failed, q.placeVal, q.countriesVal, word request] = .ok out [] ∧
      readEvaluation out = some (p.evaluate c) := by
  have B0 : (({} : Folded)).Bounded c.failed := ⟨by simp [Visibility.Sub], by simp [Visibility.Sub], by simp [Visibility.Sub]⟩
  obtain ⟨m, t, V, L⟩ := run_foldFrom (used := U) (h := Visibility.reads p.user) Hu start
  rw [hu] at V L
  have aF : (c.authorView p.user).failed = c.failed &&& Visibility.reads p.user := rfl
  have B1 : (foldRules (c.authorView p.user) (Visibility.rank p.user) {}).Bounded c.failed := by
    have := Visibility.fold_bounded (c := c.authorView p.user) (Visibility.rank p.user) (s := {})
      ⟨by simp [Visibility.Sub], by simp [Visibility.Sub], by simp [Visibility.Sub]⟩
    rw [aF] at this
    exact ⟨this.1.trans (Visibility.sub_and ..),  this.2.1.trans (Visibility.sub_and ..),  this.2.2.trans (Visibility.sub_and ..)⟩
  rw [aF] at L
  unfold Visibility.PostRules.evaluate
  simp only
  generalize hs : foldRules (c.authorView p.user) (Visibility.rank p.user) {} = s at *
  have L0 : us.isEmpty = true → s = {} := by
    intro e
    have : us = [] := by simpa using e
    rw [this] at hu; rw [← hu] at hs; exact hs.symm
  have fin : ∀ {s' : Folded} {m t}, StateV s' m t → s'.Bounded c.failed → ∃ out,
      call W (n+4) "finish" [stateVal s' m t, hyd c.failed] = .ok out [] ∧
      readEvaluation out = some (Visibility.finish s' c.failed) := fun V B => run_finish W n V B
  have second : ∀ {s : Folded} {m t}, StateV s m t → s.Bounded c.failed → ∃ m' t' out,
      call W (n+4) "fold_from" [listVal W ps P hP, q.ctx true c.failed, word (W.passFacts q true request P), stateVal s m t] =
        .ok (stateVal (foldRules c (Visibility.rank p.post) s) m' t') [] ∧
      call W (n+4) "finish" [stateVal (foldRules c (Visibility.rank p.post) s) m' t', hyd c.failed] = .ok out [] ∧
      readEvaluation out = some (Visibility.finish (foldRules c (Visibility.rank p.post) s) c.failed) := by
    intro s m t V B
    obtain ⟨m', t', V', L'⟩ := run_foldFrom (used := P) (h := hP) Hp V
    rw [hp] at V' L'
    obtain ⟨out, e, r⟩ := fin V' (Visibility.fold_bounded _ B)
    exact ⟨m', t', out, L', e, r⟩
  rw [call_eq _ rfl]
  cases us with
  | nil =>
    cases L0 rfl
    obtain ⟨m', t', out, e1, e2, r⟩ := second start B0
    refine ⟨out, ?_, by simpa using r⟩
    simp only [World.passFacts, postOpt_true] at e1
    simp only [de, runs, Src.foldPost, postPolicyVal, word_or, e1, e2, asRef_evaluation r]
  | cons u us =>
    simp only [World.passFacts, postOpt_false, List.map_cons] at L
    cases t with
    | none =>
      have t0 : s.terminal = none := by have := V.term; simpa using this.symm
      obtain ⟨m', t', out, e1, e2, r⟩ := second V B1
      refine ⟨out, ?_, by simpa [t0] using r⟩
      simp only [World.passFacts, postOpt_true] at e1
      simp only [de, runs, Src.foldPost, postPolicyVal, word_or, L, e1, e2, asRef_evaluation r]
    | some x =>
      have t1 : s.terminal.isSome = true := by have := congrArg Option.isSome V.term; simpa using this.symm
      obtain ⟨out, e2, r⟩ := fin V B1
      refine ⟨out, ?_, by simpa [t1] using r⟩
      simp only [de, runs, Src.foldPost, postPolicyVal, word_or, L, e2, asRef_evaluation r]
end DecisionProof
