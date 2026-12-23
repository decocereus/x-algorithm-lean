import AttachProof.Model
import OutcomeProof.Facts

/-! What the results of the two scorers can be, for every answer from outside. -/
namespace AttachProof
open Bridge (Val)
open OutcomeProof (M Event Reply Ensures Returns Row metric call optV usz client)
variable {F : Type} (A : Services F)

/-! ## The attached ranking -/

/-- What `ranked_by_ranker` keeps of an answer. -/
def attachOf (k : Dials F) (r : Answer F) : Option (Attach F) :=
  if k.vmRank then r.vm.bind fun v => if v.error = "" ∧ v.bytes ≠ [] then (A.core.decode v.bytes).map (⟨·, v.blob⟩) else none else none

theorem attachM_ends (k : Dials F) (r : Answer F) : Returns (attachM A k r) (· = attachOf A k r) := by
  unfold attachM attachOf
  cases k.vmRank
  · exact .pure rfl
  · simp only [ite_true]
    cases r.vm with
    | none => exact (OutcomeProof.metric_returns _ _).bind fun _ _ => .pure rfl
    | some v =>
      simp only [Option.bind_some]
      split
      · cases A.core.decode v.bytes <;> exact (OutcomeProof.metric_returns _ _).bind fun _ _ => .pure rfl
      · exact (OutcomeProof.metric_returns _ _).bind fun _ _ => .pure rfl

/-! ## Every way in which the scorers can end -/

/-- **The three lists that `PhoenixScorer::score` can give.** -/
inductive PhoenixEnd (q : Query F) (k : Dials F) (ps : List (Post F)) : List (Except (Val F) (Post F)) → Prop
  /-- No `scoring_sequence`: a default for each post. This is `Ok`. -/
  | unseen (h : q.sequence = none) : PhoenixEnd q k ps (ps.map fun _ => .ok A.blank)
  /-- The call failed: the same error for each post. -/
  | failed (h : q.sequence ≠ none) (e : Val F) (from_ : ∃ vs l, A.predict vs l = .gave (.error e)) :
    PhoenixEnd q k ps (ps.map fun _ => .error (.ctor "format!" [.str "Phoenix prediction failed: {}", e]))
  /-- There was an answer. -/
  | scored (h : q.sequence ≠ none) (now : Option Nat) (at_ : ∃ l, A.clock l = .gave now) (a : Val F) (from_ : ∃ vs l, A.predict vs l = .gave (.ok a)) :
    PhoenixEnd q k ps (ps.map fun p => .ok (fromMarks A (marksOf A q k now (A.read a) (attachOf A k (A.read a)) p)))

theorem firstSet_ends (r : Request F) : Ensures (firstSet r) fun _ => True := by
  unfold firstSet; split
  · exact .pure trivial
  · exact fun _ => trivial

theorem if_metric {c : Prop} [Decidable c] {α : Type} {P : α → Prop} {g : String} {vs : List (Val F)} {f : Unit → M F α} (h : ∀ u, Ensures (f u) P) :
    Ensures (if c then metric g vs >>= f else f ()) P := by
  split
  · exact (Ensures.any _ _).bind fun _ _ => h _
  · exact h _

theorem askPhoenix_ends (q : Query F) (k : Dials F) (now : Option Nat) (ps : List (Post F)) :
    Ensures (askPhoenix A q k now ps) fun x => ∃ vs l, A.predict vs l = .gave x := by
  unfold askPhoenix
  refine (Ensures.any _ _).bind fun _ _ => (Ensures.any _ _).bind fun r _ => (firstSet_ends r).bind fun _ _ => (Ensures.any _ _).bind fun _ _ => ?_
  refine if_metric fun _ => if_metric fun _ => if_metric fun _ => ?_
  exact .gives _ _ fun l x h => ⟨_, l, h⟩

/-- **There is no other list.** The scorer may also panic or wait forever. It is never `stuck`. -/
theorem phoenixM_ends (q : Query F) (k : Dials F) (ps : List (Post F)) : Ensures (phoenixM A q k ps) (PhoenixEnd A q k ps) := by
  unfold phoenixM
  refine (Ensures.gives (P := fun now => ∃ l, A.clock l = .gave now) _ _ fun l a h => ⟨l, h⟩).bind fun now hn => ?_
  cases s : q.sequence with
  | none => exact .pure (.unseen s)
  | some v =>
    have s' : q.sequence ≠ none := by rw [s]; simp
    refine (askPhoenix_ends A q k now ps).bind fun x hx => ?_
    cases x with
    | error e => exact .pure (.failed s' e hx)
    | ok a =>
      refine if_metric fun _ => (attachM_ends A k (A.read a)).ensures.bind fun vm hv => .pure ?_
      subst hv
      exact .scored s' now hn a hx

/-- **The three lists that `ImmersiveVideoScorer::score` can give.** -/
inductive ImmersiveEnd (ps : List (Post F)) : List (Except (Val F) (Post F)) → Prop
  /-- No post needs a score. -/
  | kept (h : ∀ p ∈ ps, p.needs = false) : ImmersiveEnd ps (ps.map fun p => .ok { A.blank with immersive := p.immersive })
  | failed (e : Val F) (h : ∃ p ∈ ps, p.needs = true) (from_ : ∃ vs l, A.predict vs l = .gave (.error e)) :
    ImmersiveEnd ps (ps.map fun _ => .error (.ctor "format!" [.str "Immersive prediction failed: {err}"]))
  | scored (h : ∃ p ∈ ps, p.needs = true) (a : Val F) (from_ : ∃ vs l, A.predict vs l = .gave (.ok a)) :
    ImmersiveEnd ps (ps.map fun p => .ok { A.blank with immersive := immersiveOf (A.read a) p })

theorem immersiveM_ends (q : Query F) (k : Dials F) (ps : List (Post F)) : Ensures (immersiveM A q k ps) (ImmersiveEnd A ps) := by
  unfold immersiveM
  cases f : ps.filter Post.needs with
  | nil => exact .pure (.kept fun p hp => by simpa using List.filter_eq_nil_iff.mp f p hp)
  | cons v vs =>
    have hv : ∃ p ∈ ps, p.needs = true := ⟨v, by have := List.mem_filter.mp (f ▸ List.mem_cons_self (a := v) (l := vs)); exact this⟩
    refine (Ensures.any _ _).bind fun r _ => (Ensures.gives (P := fun x => ∃ vs l, A.predict vs l = .gave x) _ _ fun l x h => ⟨_, l, h⟩).bind fun x hx => ?_
    cases x with
    | error e => exact .pure (.failed e hv hx)
    | ok a => exact .pure (.scored hv a hx)

variable {A} {q : Query F} {k : Dials F} {ps : List (Post F)} {rs : List (Except (Val F) (Post F))}
theorem PhoenixEnd.length (e : PhoenixEnd A q k ps rs) : rs.length = ps.length := by cases e <;> simp
theorem ImmersiveEnd.length (e : ImmersiveEnd A ps rs) : rs.length = ps.length := by cases e <;> simp

/-- A property of every end is one of the end that happened. -/
theorem ends_ok {α : Type} {m : M F α} {P : α → Prop} (e : Ensures m P) {h h' : OutcomeProof.Past F} {a : α} (x : m h = .ok a h') : P a := by
  have := e h; rw [x] at this; exact this
end AttachProof
