import OutcomeProof.Score

/-! What `scoreM` can return, and when it returns. -/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc)
variable {F α β : Type}

/-! ## Two readings of a run -/

/-- The run has a meaning, and what it returned, if it did, has the property. -/
@[reducible] def Out.Sat (P : α → Prop) : Out F α → Prop
  | .ok a _ => P a
  | .panic _ | .never _ => True
  | .stuck _ => False

/-- From every past the run has a meaning, and what it returns has the property. It may also panic or never end. -/
def Ensures (m : M F α) (P : α → Prop) : Prop := ∀ h, (m h).Sat P

/-- The run returns, and what it returns has the property. -/
def Returns (m : M F α) (P : α → Prop) : Prop := ∀ h, ∃ a h', m h = .ok a h' ∧ P a

theorem Ensures.pure {P : α → Prop} {a : α} (h : P a) : Ensures (pure a : M F α) P := fun _ => h
theorem Returns.pure {P : α → Prop} {a : α} (h : P a) : Returns (pure a : M F α) P := fun s => ⟨a, s, rfl, h⟩

theorem Ensures.bind {P : α → Prop} {Q : β → Prop} {m : M F α} {f : α → M F β} (x : Ensures m P) (y : ∀ a, P a → Ensures (f a) Q) :
    Ensures (m >>= f) Q := by
  intro h
  have x := x h
  rw [M.bind_eq]
  cases e : m h with
  | ok a h' => rw [e] at x; exact y a x h'
  | panic _ => trivial
  | never _ => trivial
  | stuck _ => rw [e] at x; exact x

theorem Returns.bind {P : α → Prop} {Q : β → Prop} {m : M F α} {f : α → M F β} (x : Returns m P) (y : ∀ a, P a → Returns (f a) Q) :
    Returns (m >>= f) Q := by
  intro h
  obtain ⟨a, h', e, p⟩ := x h
  obtain ⟨b, h'', e', q⟩ := y a p h'
  exact ⟨b, h'', by rw [M.bind_eq, e]; exact e', q⟩

theorem Ensures.mono {P Q : α → Prop} {m : M F α} (x : Ensures m P) (y : ∀ a, P a → Q a) : Ensures m Q := by
  intro h; have x := x h
  cases e : m h <;> rw [e] at x <;> first | exact y _ x | exact x

theorem Ensures.any (e : Event F) (r : List (Event F) → Reply α) : Ensures (call e r) fun _ => True := by
  intro h; unfold call; cases r h.calls <;> trivial

theorem Ensures.gives {P : α → Prop} (e : Event F) (r : List (Event F) → Reply α) (p : ∀ l a, r l = .gave a → P a) : Ensures (call e r) P := by
  intro h; unfold call
  cases x : r h.calls with
  | gave a => exact p _ _ x
  | _ => trivial

theorem Returns.call {P : α → Prop} (e : Event F) (r : List (Event F) → Reply α) (p : ∀ l, ∃ a, r l = .gave a ∧ P a) : Returns (call e r) P := by
  intro h; obtain ⟨a, x, y⟩ := p h.calls
  exact ⟨a, _, by unfold OutcomeProof.call; rw [x], y⟩

theorem metric_returns (g : String) (vs : List (Val F)) : Returns (metric g vs) fun _ => True := .call _ _ fun _ => ⟨(), rfl, trivial⟩
theorem Returns.ensures {P : α → Prop} {m : M F α} (x : Returns m P) : Ensures m P := by
  intro h; obtain ⟨a, h', e, p⟩ := x h; rw [e]; exact p

/-- The two blocks of a join, both of which have to end. -/
theorem Ensures.joined {a : M F (Val F)} {b : M F α} {P : α → Prop} (x : Ensures a fun _ => True) (y : Ensures b P) :
    Ensures (joined a b) fun p => P p.2 := by
  intro h
  have x := x h
  unfold OutcomeProof.joined
  cases e : a h with
  | ok v h' => simp only []; have y := y h'; cases e' : b h' <;> rw [e'] at y <;> exact y
  | panic h' => trivial
  | never h' => simp only []; have y := y h'; cases e' : b h' <;> rw [e'] at y <;> first | trivial | exact y
  | stuck w => rw [e] at x; exact x

theorem Returns.joined {a : M F (Val F)} {b : M F α} {P : α → Prop} (x : Returns a fun _ => True) (y : Returns b P) :
    Returns (joined a b) fun p => P p.2 := by
  intro h
  obtain ⟨v, h', e, -⟩ := x h
  obtain ⟨w, h'', e', p⟩ := y h'
  exact ⟨(v, w), h'', by unfold OutcomeProof.joined; rw [e]; simp only [e'], p⟩

/-! ## The merge, post by post -/

theorem merge_length (rows : List (Row F)) (seen : List Nat) (l : List (Nat × Cand F)) : (merge rows seen l).1.length = l.length := by
  induction l generalizing seen with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨id, c⟩ := p
    simp only [merge]
    split <;> simp [ih]

/-- **One post of the merge.** It takes the last row with its id, unless an earlier post had the same id. -/
theorem merge_get (rows : List (Row F)) (seen : List Nat) (l : List (Nat × Cand F)) (i : Nat) {id : Nat} {c : Cand F} (h : l[i]? = some (id, c)) :
    (merge rows seen l).1[i]? = some (c.maybe (if id ∈ seen ++ (l.take i).map (·.1) then none else lastRow rows id)) := by
  induction l generalizing seen i with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, d⟩ := p
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [merge, List.take_zero, List.map_nil, List.append_nil]
      split <;> rename_i e <;> simp [e, Cand.maybe]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih (a :: seen) i h
      have m : (id ∈ a :: seen ++ (l.take i).map (·.1)) = (id ∈ seen ++ (((a, d) :: l).take (i + 1)).map (·.1)) := by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.take_succ_cons, List.map_cons, eq_iff_iff]
        constructor <;> rintro (h | h | h) <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
      simp only [m] at this
      simp only [merge]
      split <;> simpa using this

/-- No row at all: nothing changes, and every post is counted. -/
theorem merge_nil (seen : List Nat) (l : List (Nat × Cand F)) : merge ([] : List (Row F)) seen l = (l.map (·.2), l.length) := by
  induction l generalizing seen with
  | nil => rfl
  | cons p l ih => simp only [merge, ih, lastRow, List.reverse_nil, List.find?_nil, ite_self, List.map_cons, List.length_cons]

theorem lastRow_mem {rows : List (Row F)} {id : Nat} {r : Row F} (h : lastRow rows id = some r) : r ∈ rows ∧ r.id = id := by
  unfold lastRow at h
  exact ⟨by simpa using List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem lastRow_none {rows : List (Row F)} {id : Nat} : lastRow rows id = none ↔ ∀ r ∈ rows, r.id ≠ id := by
  unfold lastRow; simp [List.find?_eq_none]

section
variable (O : Outside F) (b : Built) (q : Req F) (k : Knobs F) (cs : List (Cand F))

/-! ## What can come back -/

/-- What `score` returns for some reply and some labels. -/
def answer (o : ColdProof.Outcome F) (ls : List (Label F)) : Option (List (Row F)) → List (Cand F)
  | none => labelled O (locals O q cs o) ls
  | some rows => (merge rows [] ((cs.map Cand.id).zip (labelled O (locals O q cs o) ls))).1

theorem finish_returns (out : List (Cand F)) (rows : List (Row F)) :
    Returns (finish cs out rows) (· = (merge rows [] ((cs.map Cand.id).zip out)).1) := by
  unfold finish
  simp only []
  split
  · exact .bind (metric_returns _ _) fun _ _ => .pure rfl
  · exact .pure rfl

theorem answerM_returns (out : List (Cand F)) (a : Except (Val F) (List (Row F))) :
    Returns (answerM cs out a) (· = match a with | .ok rows => (merge rows [] ((cs.map Cand.id).zip out)).1 | .error _ => out) := by
  cases a with
  | ok rows => exact finish_returns cs out rows
  | error e => exact .bind (metric_returns _ _) fun _ _ => .pure rfl

theorem dnsM_ensures (req : Val F) : Ensures (dnsM O k req) fun _ => True := by
  refine .bind (.any _ _) fun a _ => ?_
  cases a <;> exact .pure trivial

theorem rankM_ensures (req : Val F) : Ensures (rankM O b q k req) fun _ => True := by
  unfold rankM
  simp only []
  split
  · refine .bind (.any _ _) fun use _ => ?_
    cases use
    · exact dnsM_ensures O k req
    · refine .bind (.any _ _) fun a _ => ?_
      cases a with
      | ok _ => exact .pure trivial
      | error _ => simp only []; split <;> first | exact dnsM_ensures O k req | exact .pure trivial
  · exact .bind (P := (· = false)) (.pure rfl) fun use e => by subst e; exact dnsM_ensures O k req

theorem note_ensures (s : String) (a : α) : Ensures (do note (F := F) s; pure a) fun _ => True :=
  .bind (metric_returns _ _).ensures fun _ _ => .pure trivial

theorem criticM_ensures (req blob : Val F) : Ensures (criticM O q k req blob) fun _ => True := by
  unfold criticM
  refine .bind (metric_returns _ _).ensures fun _ _ => .bind (.any _ _) fun a _ => ?_
  cases a with
  | error _ => exact note_ensures _ _
  | ok a => cases a with
    | none => exact note_ensures _ _
    | some r =>
      simp only []
      split
      · split <;> exact note_ensures _ _
      · exact note_ensures _ _

theorem cachedM_ensures (req : Val F) : Ensures (cachedM O b q k req) fun _ => True := by
  unfold cachedM
  split
  · split
    · exact criticM_ensures O q k req _
    · exact note_ensures _ _
  · exact .pure trivial

theorem replyM_ensures (req : Val F) : Ensures (replyM O b q k req) fun _ => True := by
  refine .bind (cachedM_ensures O b q k req) fun a _ => ?_
  cases a with
  | some _ => exact .pure trivial
  | none => exact rankM_ensures O b q k req

theorem staleM_ensures : Ensures (staleM O q) fun _ => True := by
  unfold staleM
  split
  · refine .bind (.any _ _) fun a _ => ?_
    cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact (metric_returns _ _).ensures
    · exact .pure trivial
  · exact .pure trivial

/-- **Everything that `score` can return**: what it had, or that merged with some reply. -/
theorem scoreM_ensures (o : ColdProof.Outcome F) : Ensures (scoreM O b q k cs o) fun out => ∃ ls r, out = answer O q cs o ls r := by
  unfold scoreM
  split
  · rename_i rows _
    refine .bind (metric_returns _ _).ensures fun _ _ => (finish_returns _ _ _).ensures.mono fun out e => ⟨[], some rows, ?_⟩
    rw [e]; unfold answer; congr 3; cases locals O q cs o <;> rfl
  · unfold askM
    refine .bind (.joined (P := fun _ => True) ?_ ?_) fun p _ => .bind (.any _ _) fun req _ => .bind (metric_returns _ _).ensures fun _ _ =>
      .bind (staleM_ensures O q) fun _ _ => .bind (replyM_ensures O b q k req) fun a _ => (answerM_returns _ _ _).ensures.mono fun out e => ?_
    · unfold topicsM; simp only []; split
      · rw [← call_map]; exact .any _ _
      · exact .pure trivial
    · unfold labelsM; simp only []; split
      · exact .any _ _
      · exact .pure trivial
    · cases a with
      | ok rows => exact ⟨p.2, some rows, e⟩
      | error _ => exact ⟨p.2, none, e⟩

/-! ## When it comes back -/

/-- Every service, and every function outside the texts that could fail, answers. An answer may be an error. -/
structure Outside.Answers (O : Outside F) : Prop where
  topics : ∀ vs l, ∃ a, O.topics vs l = .gave a
  labels : ∀ vs l, ∃ a, O.labels vs l = .gave a
  build : ∀ vs l, ∃ a, O.build vs l = .gave a
  recent : ∀ vs l, ∃ a, O.recent vs l = .gave a
  gate : ∀ vs l, ∃ a, O.gate vs l = .gave a
  xds : ∀ vs l, ∃ a, O.xds vs l = .gave a
  dns : ∀ vs l, ∃ a, O.dns vs l = .gave a
  phoenix : ∀ vs l, ∃ a, O.phoenix vs l = .gave a

variable {O}
theorem answered (e : Event F) {r : List (Event F) → Reply α} (h : ∀ l, ∃ a, r l = .gave a) : Returns (call e r) fun _ => True :=
  .call _ _ fun l => let ⟨a, x⟩ := h l; ⟨a, x, trivial⟩

theorem note_returns (s : String) (a : α) : Returns (do note (F := F) s; pure a) fun _ => True :=
  .bind (metric_returns _ _) fun _ _ => .pure trivial

theorem dnsM_returns (A : O.Answers) (req : Val F) : Returns (dnsM O k req) fun _ => True := by
  refine .bind (answered _ (A.dns _)) fun a _ => ?_
  cases a <;> exact .pure trivial

theorem rankM_returns (A : O.Answers) (req : Val F) : Returns (rankM O b q k req) fun _ => True := by
  unfold rankM
  simp only []
  split
  · refine .bind (answered _ (A.gate _)) fun use _ => ?_
    cases use
    · exact dnsM_returns k A req
    · refine .bind (answered _ (A.xds _)) fun a _ => ?_
      cases a with
      | ok _ => exact .pure trivial
      | error _ => simp only []; split <;> first | exact dnsM_returns k A req | exact .pure trivial
  · exact .bind (P := (· = false)) (.pure rfl) fun use e => by subst e; exact dnsM_returns k A req

theorem criticM_returns (A : O.Answers) (req blob : Val F) : Returns (criticM O q k req blob) fun _ => True := by
  unfold criticM
  refine .bind (metric_returns _ _) fun _ _ => .bind (answered _ (A.phoenix _)) fun a _ => ?_
  cases a with
  | error _ => exact note_returns _ _
  | ok a => cases a with
    | none => exact note_returns _ _
    | some r =>
      simp only []
      split
      · split <;> exact note_returns _ _
      · exact note_returns _ _

theorem replyM_returns (A : O.Answers) (req : Val F) : Returns (replyM O b q k req) fun _ => True := by
  refine .bind (P := fun _ => True) ?_ fun a _ => ?_
  · unfold cachedM
    split
    · split
      · exact criticM_returns q k A req _
      · exact note_returns _ _
    · exact .pure trivial
  · cases a with
    | some _ => exact .pure trivial
    | none => exact rankM_returns b q k A req

/-- **If everyone answers, `score` returns.** -/
theorem scoreM_returns (A : O.Answers) (o : ColdProof.Outcome F) : Returns (scoreM O b q k cs o) fun _ => True := by
  unfold scoreM
  split
  · exact .bind (metric_returns _ _) fun _ _ h => let ⟨a, h', e, _⟩ := finish_returns cs _ _ h; ⟨a, h', e, trivial⟩
  · unfold askM
    refine .bind (.joined (P := fun _ => True) ?_ ?_) fun p _ => .bind (answered _ (A.build _)) fun req _ => .bind (metric_returns _ _) fun _ _ =>
      .bind (P := fun _ => True) ?_ fun _ _ => .bind (replyM_returns b q k A req) fun a _ h =>
        let ⟨a, h', e, _⟩ := answerM_returns cs _ a h; ⟨a, h', e, trivial⟩
    · unfold topicsM; simp only []; split
      · rw [← call_map]; exact answered _ fun l => (A.topics _ l).elim fun a x => ⟨.list a, by rw [x]; rfl⟩
      · exact .pure trivial
    · unfold labelsM; simp only []; split
      · exact answered _ (A.labels _)
      · exact .pure trivial
    · unfold staleM
      split
      · refine .bind (answered _ (A.recent _)) fun a _ => ?_
        cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false]
        · exact metric_returns _ _
        · exact .pure trivial
      · exact .pure trivial
end
end OutcomeProof
