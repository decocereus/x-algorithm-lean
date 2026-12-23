import AttachProof.Facts

/-! What the two stages can leave in the list of posts. -/
namespace AttachProof
open Bridge (Val)
open OutcomeProof (M Fn Past Event Reply Ensures Returns Row metric call optV usz u64 client mapFind)
variable {F : Type} (A : Services F) (q : Query F) (k : Dials F)

/-- **What Phoenix's stage can leave.** -/
inductive PhoenixLeaves (ps : List (Post F)) : List (Post F) → Prop
  /-- Switched off: every post stays as it was. -/
  | off (h : phoenixOn A q = false) : PhoenixLeaves ps ps
  /-- On, without a `scoring_sequence`: **all nine fields are reset**, also those of cached posts. -/
  | reset (h : phoenixOn A q = true) (s : q.sequence = none) : PhoenixLeaves ps (ps.map fun p => { p with marks := A.blank.marks })
  /-- The call failed: every post stays as it was. -/
  | failed (h : phoenixOn A q = true) (s : q.sequence ≠ none) (e : Val F) (from_ : ∃ vs l, A.predict vs l = .gave (.error e)) : PhoenixLeaves ps ps
  /-- An answer: each post gets what the answer has under its original id. -/
  | written (h : phoenixOn A q = true) (s : q.sequence ≠ none) (now : Option Nat) (at_ : ∃ l, A.clock l = .gave now) (a : Val F)
      (from_ : ∃ vs l, A.predict vs l = .gave (.ok a)) :
    PhoenixLeaves ps (ps.map fun p => { p with marks := marksOf A q k now (A.read a) (attachOf A k (A.read a)) p })

/-- **What the immersive stage can leave.** -/
inductive ImmersiveLeaves (ps : List (Post F)) : List (Post F) → Prop
  | off (h : immersiveOn A q k = false) : ImmersiveLeaves ps ps
  /-- No post needs a score, and nobody is asked. -/
  | idle (h : immersiveOn A q k = true) (n : ∀ p ∈ ps, p.needs = false) : ImmersiveLeaves ps ps
  | failed (h : immersiveOn A q k = true) (n : ∃ p ∈ ps, p.needs = true) (e : Val F) (from_ : ∃ vs l, A.predict vs l = .gave (.error e)) :
    ImmersiveLeaves ps ps
  | written (h : immersiveOn A q k = true) (n : ∃ p ∈ ps, p.needs = true) (a : Val F) (from_ : ∃ vs l, A.predict vs l = .gave (.ok a)) :
    ImmersiveLeaves ps (ps.map fun p => { p with immersive := immersiveOf (A.read a) p })

/-! ## Writing back a whole list -/

theorem writeBack_ok (g : Post F → Post F → Post F) (f : Post F → Post F) (ps : List (Post F)) :
    writeBack g ps (ps.map fun p => .ok (f p)) = ps.map fun p => g p (f p) := by
  unfold writeBack; induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]; rfl
theorem writeBack_error (g : Post F → Post F → Post F) (e : Val F) (ps : List (Post F)) : writeBack g ps (ps.map fun _ => .error e) = ps := by
  unfold writeBack; induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]; rfl

theorem Ensures.map {α β : Type} {m : M F α} {f : α → β} {P : β → Prop} (h : Ensures m fun a => P (f a)) : Ensures (f <$> m) P := by
  rw [OutcomeProof.map_as_bind]; exact h.bind fun a p => .pure p

theorem phoenixStage_leaves (h : phoenixOn A q = true) (ps : List (Post F)) : Ensures (phoenixStage A q k ps) (PhoenixLeaves A q k ps) := by
  refine Ensures.map ((phoenixM_ends A q k ps).mono fun rs e => ?_)
  cases e with
  | unseen s => rw [writeBack_ok]; exact .reset h s
  | failed s e f => rw [writeBack_error]; exact .failed h s e f
  | scored s now n a f => rw [writeBack_ok]; exact .written h s now n a f

theorem immersiveStage_leaves (h : immersiveOn A q k = true) (ps : List (Post F)) : Ensures (immersiveStage A q k ps) (ImmersiveLeaves A q k ps) := by
  refine Ensures.map ((immersiveM_ends A q k ps).mono fun rs e => ?_)
  cases e with
  | kept n =>
    rw [writeBack_ok, show (ps.map fun p => p.immerse { A.blank with immersive := p.immersive }) = ps from List.map_id' ps]
    exact .idle h n
  | failed e n f => rw [writeBack_error]; exact .failed h n e f
  | scored n a f => rw [writeBack_ok]; exact .written h n a f

/-- **Both stages.** The second one sees what the first one left. -/
theorem pairM_leaves (ps : List (Post F)) : Ensures (pairM A q k ps) fun out => ∃ mid, PhoenixLeaves A q k ps mid ∧ ImmersiveLeaves A q k mid out := by
  unfold pairM
  have second : ∀ mid, PhoenixLeaves A q k ps mid → Ensures (if immersiveOn A q k then immersiveStage A q k mid else pure mid)
      fun out => ∃ mid, PhoenixLeaves A q k ps mid ∧ ImmersiveLeaves A q k mid out := by
    intro mid hm
    split
    · rename_i h; exact (immersiveStage_leaves A q k h mid).mono fun out e => ⟨mid, hm, e⟩
    · rename_i h; exact .pure ⟨mid, hm, .off (by simpa using h)⟩
  cases h : phoenixOn A q
  · exact (Ensures.pure (P := PhoenixLeaves A q k ps) (.off h)).bind second
  · exact (phoenixStage_leaves A q k h ps).bind second

/-! ## What stays -/

/-- `p'` is `p` with other marks and other immersive scores. Every other field is the same, so also the ids. -/
def Same (p p' : Post F) : Prop := p' = { p with marks := p'.marks, immersive := p'.immersive }

variable {A q k} {ps mid out : List (Post F)}

theorem Same.post {p p' : Post F} (h : Same p p') : p'.post = p.post := by rw [h]
theorem Same.trans {p p' p'' : Post F} (h : Same p p') (g : Same p' p'') : Same p p'' := by
  unfold Same at *; rw [g, h]

/-- The list has the same posts in the same places. -/
def Kept (ps out : List (Post F)) : Prop := out.length = ps.length ∧ ∀ (i : Nat) (p : Post F), ps[i]? = some p → ∃ p', out[i]? = some p' ∧ Same p p'

theorem Kept.refl (ps : List (Post F)) : Kept ps ps := ⟨rfl, fun _ p h => ⟨p, h, rfl⟩⟩
theorem Kept.map (f : Post F → Post F) (h : ∀ p, Same p (f p)) (ps : List (Post F)) : Kept ps (ps.map f) :=
  ⟨by simp, fun i p e => ⟨f p, by simp [e], h p⟩⟩
theorem Kept.trans (h : Kept ps mid) (g : Kept mid out) : Kept ps out :=
  ⟨g.1.trans h.1, fun i p e => let ⟨p', e', s⟩ := h.2 i p e; let ⟨p'', e'', s'⟩ := g.2 i p' e'; ⟨p'', e'', s.trans s'⟩⟩

theorem Kept.eq_map {β : Type} (h : Kept ps out) (f : Post F → β) (g : ∀ p p', Same p p' → f p' = f p) : out.map f = ps.map f := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases e : ps[i]? with
  | none => rw [List.getElem?_eq_none_iff] at e; rw [List.getElem?_eq_none (by have := h.1; omega)]
  | some p => obtain ⟨p', e', s⟩ := h.2 i p e; rw [e']; exact congrArg some (g p p' s)
theorem Kept.ids (h : Kept ps out) : out.map Post.id = ps.map Post.id := h.eq_map _ fun p p' s => by unfold Post.id; rw [s.post]
theorem Kept.originals (h : Kept ps out) : out.map Post.original = ps.map Post.original := h.eq_map _ fun p p' s => by unfold Post.original; rw [s.post]

theorem PhoenixLeaves.kept (h : PhoenixLeaves A q k ps mid) : Kept ps mid := by
  cases h with
  | off | failed => exact .refl _
  | reset | written => exact .map _ (fun _ => by exact rfl) _
theorem ImmersiveLeaves.kept (h : ImmersiveLeaves A q k mid out) : Kept mid out := by
  cases h with
  | off | idle | failed => exact .refl _
  | written => exact .map _ (fun _ => by exact rfl) _
/-- The immersive stage does not touch the nine fields. -/
theorem ImmersiveLeaves.marks (h : ImmersiveLeaves A q k mid out) : out.map (·.marks) = mid.map (·.marks) := by
  cases h with
  | off | idle | failed => rfl
  | written => rw [List.map_map]; rfl
/-- Phoenix's stage does not touch the immersive scores. -/
theorem PhoenixLeaves.immersive (h : PhoenixLeaves A q k ps mid) : mid.map (·.immersive) = ps.map (·.immersive) := by
  cases h with
  | off | failed => rfl
  | reset | written => rw [List.map_map]; rfl

/-! ## The picks -/

theorem mapIdx_append (l r : List (Pick F)) : (l ++ r).mapIdx (fun i p => (i, p)) = l.mapIdx (fun i p => (i, p)) ++ r.mapIdx fun i p => (i + l.length, p) := by
  rw [List.mapIdx_append]

theorem find_ids (l : List (Pick F)) (f : Nat → Nat) (id : Nat) (h : ∀ p ∈ l, p.id ≠ id) :
    (l.mapIdx fun i p => (f i, p)).reverse.find? (·.2.id = id) = none := by
  rw [List.find?_eq_none]
  intro x m
  rw [List.mem_reverse, List.mem_mapIdx] at m
  obtain ⟨i, lt, rfl⟩ := m
  simpa using h _ (List.getElem_mem lt)

/-- No pick for this post: no slot and no probability. -/
theorem slotOf_missing {picks : List (Pick F)} {id : Nat} (h : ∀ p ∈ picks, p.id ≠ id) : slotOf picks id = none := by
  unfold slotOf; rw [find_ids picks (fun i => i) id h]; rfl

/-- **The last pick with an id wins,** and its place in the list is the slot. -/
theorem slotOf_last {before later : List (Pick F)} {x : Pick F} (h : ∀ p ∈ later, p.id ≠ x.id) :
    slotOf (before ++ x :: later) x.id = some (before.length, x.prob) := by
  unfold slotOf
  rw [mapIdx_append, List.mapIdx_cons, List.reverse_append, List.reverse_cons, List.append_assoc, List.find?_append,
    show (later.mapIdx fun i p => (i + 1 + before.length, p)) = later.mapIdx fun i p => ((fun i => i + 1 + before.length) i, p) from rfl,
    find_ids later _ x.id h]
  simp

/-! ## When both come back -/

/-- Everyone who is asked answers. An answer may be an error. The request has at least one candidate set. -/
structure Services.Answers (A : Services F) : Prop where
  clock : ∀ l, ∃ a, A.clock l = .gave a
  counts : ∀ vs l, ∃ a, A.counts vs l = .gave a
  build : ∀ vs l, ∃ r, A.build vs l = .gave r ∧ r.sets ≠ []
  engagers : ∀ vs l, ∃ a, A.engagers vs l = .gave a
  buildImmersive : ∀ vs l, ∃ a, A.buildImmersive vs l = .gave a
  predict : ∀ vs l, ∃ a, A.predict vs l = .gave a

theorem Returns.map {α β : Type} {m : M F α} {f : α → β} (h : Returns m fun _ => True) : Returns (f <$> m) fun _ => True := by
  rw [OutcomeProof.map_as_bind]; exact h.bind fun a p => .pure trivial

theorem metric_then {c : Prop} [Decidable c] {α : Type} {P : α → Prop} {g : String} {vs : List (Val F)} {f : Unit → M F α} (h : ∀ u, Returns (f u) P) :
    Returns (if c then metric g vs >>= f else f ()) P := by
  split
  · exact (OutcomeProof.metric_returns _ _).bind fun _ _ => h _
  · exact h _

theorem phoenixM_returns (R : A.Answers) (ps : List (Post F)) : Returns (phoenixM A q k ps) fun _ => True := by
  unfold phoenixM
  refine (OutcomeProof.answered _ R.clock).bind fun now _ => ?_
  split
  · exact .pure trivial
  · refine Returns.bind (P := fun _ => True) ?_ fun x _ => ?_
    · unfold askPhoenix
      refine (OutcomeProof.answered _ (R.counts _)).bind fun c _ => (Returns.call (P := fun r => r.sets ≠ []) _ _ (R.build _)).bind fun r hr => ?_
      have f : Returns (firstSet r) fun _ => True := by
        unfold firstSet; split
        · exact .pure trivial
        · rename_i e; exact absurd e hr
      exact f.bind fun _ _ => (OutcomeProof.answered _ (R.engagers _)).bind fun _ _ =>
        metric_then fun _ => metric_then fun _ => metric_then fun _ => OutcomeProof.answered _ (R.predict _)
    · cases x with
      | error e => exact .pure trivial
      | ok a => exact metric_then fun _ => (attachM_ends A k (A.read a)).bind fun _ _ => .pure trivial

theorem immersiveM_returns (R : A.Answers) (ps : List (Post F)) : Returns (immersiveM A q k ps) fun _ => True := by
  unfold immersiveM
  split
  · exact .pure trivial
  · refine (OutcomeProof.answered _ (R.buildImmersive _)).bind fun r _ => (OutcomeProof.answered _ (R.predict _)).bind fun x _ => ?_
    cases x <;> exact .pure trivial

theorem pairM_returns (R : A.Answers) (ps : List (Post F)) : Returns (pairM A q k ps) fun _ => True := by
  unfold pairM
  have second : ∀ mid, Returns (if immersiveOn A q k then immersiveStage A q k mid else pure mid) fun _ => True := by
    intro mid; split
    · exact Returns.map (immersiveM_returns R mid)
    · exact .pure trivial
  cases h : phoenixOn A q
  · exact (Returns.pure (a := ps) (P := fun _ => True) trivial).bind fun mid _ => second mid
  · exact (Returns.map (phoenixM_returns R ps) : Returns (phoenixStage A q k ps) _).bind fun mid _ => second mid
end AttachProof
