import FollowingProof.Server

/-!
The assumptions can be met. `running` takes any components for both pipelines, the texts of the source, and joins them for real: the first source of
Following runs its text, and that runs the text of the inner pipeline.
-/
namespace FollowingProof
open WiringProof (Built Works Wiring reversePosts following reverseChron)
open RunnerComposition (sortKeys sortKeys_sorts)
open StageProof (Val M sourceCall)
open StageRunner (inTurn)
variable {X K : Type}

abbrev Q (X : Type) := ServerProof.Query X
abbrev C (X : Type) := ServerProof.FeedItem X

/-! ## The inner pipeline -/

/-- The text of `execute_stages` with the lists of the inner pipeline and components that do what `P` says. -/
def chronRun (P : Works (Q X) ForYou.Entry.Candidate) (q : Q X) : ServerProof.M (ServerProof.Event X K) Empty (Chron X) := fun _ =>
  match StageProof.run (RunnerProof.composed (reverseChron.leaves P.flag P.leaves) (reverseChron.fetches (P.fetches false))
      (P.crew reverseChron (fun _ => { unstable := sortKeys }) fun _ => false)) StageProof.Src.executeStages [.self, .query q] [] with
  | .ok (.struct "PipelineResult" [("retrieved_candidates", .cands r), ("filtered_candidates", .cands f), ("selected_candidates", .cands s), ("query", .arc (.query q))], _) _ =>
    .ok ⟨q, r, f, s, []⟩ []
  | .ok _ _ => .stuck
  | .panic _ => .panic []
  | .never _ => .never []
  | .stuck => .stuck

theorem chronRun_runs {A : Around X K} {P : Works (Q X) ForYou.Entry.Candidate} (e : A.chron = chronRun P) : A.Runs P ∧ A.Leaves := by
  constructor
  · intro q g c u ran
    rw [e] at ran
    unfold chronRun at ran
    split at ran
    · next r f s q' _ _ done =>
      injection ran with a _
      subst a
      refine ⟨_, _, _, _, _, _, _, WiringProof.works_obeyed_gives P false, ?_, done⟩
      exact fun _ => sortKeys_sorts
    all_goals cases ran
  · intro q g c u ran
    rw [e] at ran
    unfold chronRun at ran
    split at ran
    · injection ran with _ b; subst b; rfl
    all_goals cases ran

/-! ## The join -/

def readReply : ServerProof.V X → Option (Option (List (C X)))
  | .ok v => (ServerProof.asItems v).map some
  | .err _ => some none
  | _ => none

/-- `Source::run` from its text. A write to a cell becomes an event of the runner. -/
def fromText (A : Around X K) (q : Q X) : M (Q X) (C X) Built (Option (List (C X))) := fun _ =>
  match ServerProof.run (A.world 6) PathProof.Src.sourceRun [self, ServerProof.queryV q, .tag "PipelineStage::Source"] [] with
  | .ok (v, _) u => (match readReply v with | some r => .ok r ((callWrites u).map fun w => cellSet w.1 w.2) | none => .stuck)
  | .panic u => .panic ((callWrites u).map fun w => cellSet w.1 w.2)
  | .never u => .never ((callWrites u).map fun w => cellSet w.1 w.2)
  | _ => .stuck

/-- One future of the join. -/
def askText (A : Around X K) (W : Works (Q X) (C X)) : Val (Q X) (C X) Built → M (Q X) (C X) Built (Option (List (C X)))
  | .fut (.comp .source k) _ [.query q, t] => StageProof.call ⟨.comp .source k, "run", [.query q, t]⟩ <|
    if k = reversePosts then fromText A q else pure (W.source k q)
  | _ => StageProof.panic

theorem writes_sets (ws : List Write) : writesOf (Q := Q X) (C := C X) (K := Built) (ws.map fun w => cellSet w.1 w.2) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold writesOf at ih ⊢
    rw [List.map_cons, List.filterMap_cons_some (asWrite_set w.1 w.2), ih]

/-- A reply that the runner can use was read back right, if it is a list of items or an error. -/
theorem read_replied {A : Around X K} (published : A.source = Src.source ∧ A.post = Src.toScoredPost) {q : Q X} {a : Nat} (cell : CellAt q a)
    {g u : ServerProof.History X K} {v : ServerProof.V X} {outs : List (ServerProof.V X)} {r : Option (List (C X))}
    (ran : ServerProof.run (A.world 6) PathProof.Src.sourceRun [self, ServerProof.queryV q, .tag "PipelineStage::Source"] g = .ok (v, outs) u)
    (e : readReply v = some r) : Replied v r := by
  rw [A.run_text published 0 cell] at ran
  obtain ⟨is, _, _, _, x, _⟩ := ServerProof.ok_bind.mp ran
  obtain ⟨x, _⟩ := ServerProof.ok_pure.mp x
  injection x with x _
  subst x
  simp only [readReply, ServerProof.asItems_enc, Option.map_some, Option.some.injEq] at e
  subst e
  rfl

section
variable {A : Around X K} (published : A.source = Src.source ∧ A.post = Src.toScoredPost) {W : Works (Q X) (C X)}
include published

theorem ask_gave {k : Built} {q : Q X} {a : Nat} (cell : CellAt q a) : Tells (askText A W (sourceCall q k)) (Gave A k q) := by
  refine .call rfl fun h r t e => ?_
  unfold Gave
  split at e
  · next first =>
    rw [ite_eq_left first]
    unfold fromText at e
    split at e
    · next v outs u ran =>
      split at e
      · next r' rd =>
        injection e with e1 e2
        subst e1 e2
        exact ⟨[], v, outs, u, ran, read_replied published cell ran rd, writes_sets _⟩
      · cases e
    all_goals cases e
  · next other =>
    rw [ite_eq_right other]
    injection e with _ e
    subst e
    rfl

theorem each_gave {q : Q X} {a : Nat} (cell : CellAt q a) (ks : List Built) : Tells (StageProof.each (askText A W) (ks.map (sourceCall q))) fun rs w =>
    ∃ ws : List (List Write), rs.length = ks.length ∧ ws.length = ks.length ∧
      (∀ (i : Nat) k r w, ks[i]? = some k → rs[i]? = some r → ws[i]? = some w → Gave A k q r w) ∧ w = ws.flatten := by
  induction ks with
  | nil => exact .pure ⟨[], rfl, rfl, fun i k r w e => by simp at e, rfl⟩
  | cons k ks ih =>
    refine .bind (ask_gave published cell) fun r w g => .last ih fun rs w' x => .pure ⟨rfl, ?_⟩
    obtain ⟨ws, l1, l2, each, rfl⟩ := x
    refine ⟨w :: ws, by simp [l1], by simp [l2], fun i k' r' w' e1 e2 e3 => ?_, rfl⟩
    cases i with
    | zero => simp at e1 e2 e3; subst e1 e2 e3; exact g
    | succ i => simp at e1 e2 e3; exact each i k' r' w' e1 e2 e3

/-- **The contract of `join_all` holds** for sources that run from first to last, and for sources that run from last to first. -/
theorem join_gave (reversed : Bool) {q : Q X} {a : Nat} (cell : CellAt q a) (ks : List Built) :
    Tells (inTurn (askText A W) reversed (ks.map (sourceCall q))) fun rs w => ∃ ws : List (List Write), rs.length = ks.length ∧ ws.length = ks.length ∧
      (∀ (i : Nat) k r w, ks[i]? = some k → rs[i]? = some r → ws[i]? = some w → Gave A k q r w) ∧ w.Perm ws.flatten := by
  cases reversed with
  | false => exact (each_gave published cell ks).mono fun rs w ⟨ws, a, b, c, e⟩ => ⟨ws, a, b, c, e ▸ .refl _⟩
  | true =>
    simp only [inTurn, ite_true, ← bind_pure_comp, ← List.map_reverse]
    refine .last (each_gave published cell ks.reverse) fun rs w x => .pure ⟨rfl, ?_⟩
    obtain ⟨ws, l1, l2, each, rfl⟩ := x
    rw [List.length_reverse] at l1 l2
    refine ⟨ws.reverse, by simpa using l1, by simpa using l2, fun i k r w e1 e2 e3 => ?_, (List.reverse_perm ws).symm.flatten⟩
    have l : i < ks.length := (List.getElem?_eq_some_iff.mp e1).1
    refine each (ks.length - 1 - i) k r w ?_ ?_ ?_
    · rw [List.getElem?_reverse (by omega), show ks.length - 1 - (ks.length - 1 - i) = i by omega]; exact e1
    · rw [List.getElem?_reverse (by omega), l1] at e2; exact e2
    · rw [List.getElem?_reverse (by omega), l2] at e3; exact e3
end

/-! ## The whole pipeline -/

/-- **Both pipelines with components that answer.** `W` are those of Following, `P` those of the inner pipeline. The source runs `source` and `post`, which
are the published texts except in the negative controls. -/
def Host.running (base : ServerProof.Services X K) (F : Facts X) (W : Works (Q X) (C X)) (P : Works (Q X) ForYou.Entry.Candidate) (item : C X → X)
    (page : ForYou.Entry.Pagination → X) (reversed : Bool := false) (source : Bridge.Rs := Src.source) (post : Bridge.Rs := Src.toScoredPost) : Host X K :=
  let A : Around X K := { base, facts := F, chron := chronRun P, source, post }
  { around := A, on := W.on, flag := W.flag, L := W.leaves, F := { W.fetches false with join := inTurn (askText A W) reversed }
    query := fun _ => W.queryComp, part := fun _ => W.hydrator, sched := fun _ => { unstable := sortKeys }, dropped := fun _ => false, item, page }

/-- **All assumptions can be met**, for every choice of the components. Only `update` of the three query hydrators has to be the one of its text. -/
theorem running_good (base : ServerProof.Services X K) (F : Facts X) (W : Works (Q X) (C X)) (P : Works (Q X) ForYou.Entry.Candidate) (item : C X → X)
    (page : ForYou.Entry.Pagination → X) (reversed : Bool) (fns : Fns X) (updates : Updates F fns W.query) :
    (Host.running base F W P item page reversed).Good ∧ (Host.running base F W P item page reversed).around.Runs P where
  left := {
    assumed := {
      published := ⟨rfl, rfl⟩
      inner := (chronRun_runs rfl).2
      enable := ⟨fun _ _ => .pure _, fun _ _ => .pure _, fun _ _ => .pure _, fun _ _ => .pure _, fun _ _ => rfl, fun _ _ => WiringProof.withEnable_on _ _⟩
      silent := ⟨fun _ _ => .pure rfl, fun _ _ _ _ => .pure rfl, fun _ _ => .pure rfl, fun _ _ _ => .pure rfl, fun _ _ _ => .pure rfl, fun _ _ => .pure rfl,
        fun _ _ _ => .pure rfl, fun _ _ => .pure rfl, fun _ => .pure rfl, fun _ => .pure rfl⟩
      join := fun ks _ _ h rs t cell e => join_gave ⟨rfl, rfl⟩ reversed cell ks h rs t e
      updates := fun _ => ⟨fns, updates⟩ }
    sorts := fun _ => sortKeys_sorts }
  right := (chronRun_runs rfl).1

end FollowingProof
