import PushProof.Runs
import BlenderProof.NoAdsFeed

/-!
The three texts that touch the push item, for any fuel: `partition_feed_items` keeps one that came in, `pin_push_to_home` puts it into the feed, and between them nothing reaches it.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} {W : World X}

/-- What `push_to_home` may hold: nothing, or an allowed payload. The evaluator reads a variable that is not there as its name, and the proof does not have to rule that out: no `Some(pth)` takes it. -/
def Maybe (O : X → Prop) (v : Val X) : Prop := v = .none ∨ (∃ x, v = .some (.load x) ∧ O x) ∨ v = .tag "push_to_home"

theorem Maybe.fine {v : Val X} (h : Maybe W.O v) : Fine W v := by rcases h with rfl | ⟨x, rfl, _⟩ | rfl <;> simp
theorem Maybe.borrow {O : X → Prop} {v : Val X} (h : Maybe O v) : v.borrow = v := by rcases h with rfl | ⟨x, rfl, _⟩ | rfl <;> rfl
theorem Maybe.owns {O : X → Prop} {v : Val X} (h : Maybe O v) : v.owns = false := by rcases h with rfl | ⟨x, rfl, _⟩ | rfl <;> rfl

/-! ### From one ground to a lower one -/

mutual
theorem fine_lift {V : World X} (hb : V.base < W.base) (ho : ∀ x, W.O x → V.O x) {v : Val X} (h : Fine W v) : Fine V v := by
  cases v with
  | some v => simp only [Fine] at h ⊢; exact fine_lift hb ho h
  | list vs => simp only [Fine] at h ⊢; exact fines_lift hb ho h
  | tup vs => simp only [Fine] at h ⊢; exact fines_lift hb ho h
  | con n vs => simp only [Fine] at h ⊢; exact ⟨fun e => let ⟨x, a, o⟩ := h.1 e; ⟨x, a, ho x o⟩, fines_lift hb ho h.2⟩
  | struct n fs => simp only [Fine] at h ⊢; exact ⟨h.1, fields_lift hb ho h.2⟩
  | tag n => exact h
  | ref r => simp only [Fine, World.may] at h ⊢; omega
  | clo l d ps b => simp only [Fine] at h ⊢; exact ⟨by omega, h.2.1, fun e => by omega⟩
  | _ => simp [Fine]
theorem fines_lift {V : World X} (hb : V.base < W.base) (ho : ∀ x, W.O x → V.O x) {vs : List (Val X)} (h : Fines W vs) : Fines V vs := by
  cases vs with
  | nil => simp
  | cons v vs => simp only [fines_cons] at h ⊢; exact ⟨fine_lift hb ho h.1, fines_lift hb ho h.2⟩
theorem fields_lift {V : World X} (hb : V.base < W.base) (ho : ∀ x, W.O x → V.O x) {fs : List (String × Val X)} (h : FineFields W fs) : FineFields V fs := by
  cases fs with
  | nil => simp
  | cons p fs => simp only [fields_cons] at h ⊢; exact ⟨fine_lift hb ho h.1, fields_lift hb ho h.2⟩
end

/-! ### Rules for a text that is run by hand -/

section
variable {c : Bool} {ev : Rs → M X (Val X)}

theorem seq_cons {P : Val X → Prop} {e r : Rs} (h : Stays W c P (ev e)) (hr : Stays W c (Fine W) (seq ev r)) (ne : r ≠ .nil) : Stays W c (Fine W) (seq ev (.cons e r)) := by
  cases r with
  | nil => exact absurd rfl ne
  | _ => exact h.bind fun _ _ => hr
theorem args_cons {P : Val X → Prop} {Q : List (Val X) → Prop} {e r : Rs} (h : Stays W c P (ev e)) (hr : Stays W c Q (args ev r)) :
    Stays W c (fun l => ∃ v vs, l = v :: vs ∧ P v ∧ Q vs) (args ev (.cons e r)) :=
  h.bind fun v hv => hr.bind fun vs hvs => stays_pure ⟨v, vs, rfl, hv, hvs⟩
theorem args_nil : Stays W c (fun l => l = []) (args ev .nil) := stays_pure rfl
theorem inits_cons {P : Val X → Prop} {Q : List (String × Val X) → Prop} {f : String} {e r : Rs} (h : Stays W c P (ev e)) (hr : Stays W c Q (inits ev r)) :
    Stays W c (fun l => ∃ v vs, l = (f, v) :: vs ∧ P v ∧ Q vs) (inits ev (.cons (.init f e) r)) :=
  h.bind fun v hv => hr.bind fun vs hvs => stays_pure ⟨v, vs, rfl, hv, hvs⟩
theorem inits_nil : Stays W c (fun l => l = []) (inits ev .nil) := stays_pure rfl

theorem stays_for {T : Texts} {R : Reads X} {p e b : Rs} (hp : c = true → W.binds p = true) (he : Stays W c (Fine W) (ev e)) (hb : Stays W c (Fine W) (ev b)) :
    Stays W c (Fine W) (step T R ev (.forE p e b)) := by
  refine he.bind fun v hv => ?_
  split
  · rename_i l hl
    have hl := items_fine hl hv
    refine stays_loop fun v m => Stays.bind (P := fun _ => True) ?_ fun _ _ => hb.bind fun _ _ => stays_pure trivial
    refine (stays_lift (bind_fine _ (fines_iff.1 hl v m) hp)).bind fun a ha => ?_
    split
    · exact stays_push (ha _ rfl)
    · exact stays_fails
  · exact stays_fails
theorem stays_struct {T : Texts} {R : Reads X} {Q : List (String × Val X) → Prop} {n : String} {fs : Rs} (hf : Stays W c Q (inits ev fs)) :
    Stays W c (fun v => ∃ t l, v = .struct (named t n) l ∧ Q l) (step T R ev (.struct n fs .nil)) := by
  intro s hs hc
  cases s with
  | nil => exact hs.elim
  | cons f s =>
    rw [run_struct]; split
    · trivial
    · exact (hf _ hs hc).bind fun l t ql ht g => ⟨⟨_, _, rfl, ql⟩, ht, Grown.rfl⟩

theorem seq_no {e r : Rs} {s : St X} {w : Why} (h : ev e s = .no w) : seq ev (.cons e r) s = .no w := by
  cases r with
  | nil => exact h
  | _ => show (do let _ ← ev e; seq ev _ : M X (Val X)) s = _; rw [run_bind, h]
/-- One statement whose outcome is known, or that gives nothing. -/
theorem seq_known {Φ : Out X (Val X) → Prop} {e r : Rs} {s t : St X} {v : Val X} (no : ∀ w, Φ (.no w)) (h : (∃ w, ev e s = .no w) ∨ ev e s = .ok v t) (ne : r ≠ .nil)
    (hr : Φ (seq ev r t)) : Φ (seq ev (.cons e r) s) := by
  have : seq ev (.cons e r) s = (do let _ ← ev e; seq ev r : M X (Val X)) s := by cases r <;> first | exact absurd rfl ne | rfl
  rw [this, run_bind]
  rcases h with ⟨w, h⟩ | h <;> rw [h]
  · exact no w
  · exact hr
end

/-- What is known of a kept variable is there when it is read. -/
theorem find_kept {x : String} (hx : W.names.contains x = true) {l : List (String × Val X)} (h : GroundEnv W l) {p} (e : find x l = some p) : W.holds x p.2 := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨y, v⟩ := a; simp only [GroundEnv] at h
    simp only [find] at e; split at e
    · rename_i hy; subst hy; cases e
      rcases h.1 with k | k
      · exact k.2.2.2
      · have := World.names_of k.2.1; rw [hx] at this; cases this
    · exact ih h.2 e
theorem read_kept {R : Reads X} (hx : W.names.contains "push_to_home" = true) (hv : ∀ v, W.holds "push_to_home" v → Maybe W.O v) (n : Nat) :
    Stays W true (Maybe W.O) (eval published R n (.var "push_to_home")) := by
  rcases n with _ | n
  · exact stays_fails
  intro s hs hc
  cases s with
  | nil => exact hs.elim
  | cons f fs =>
    have hl : fs.length = W.base := by simpa using hc.1 rfl
    rw [run_eval, run_var, run_bind, run_variable]
    cases e : find "push_to_home" f.env with
    | none => exact ⟨.inr (.inr rfl), hs, Grown.rfl⟩
    | some p =>
      have := hv _ (find_kept hx (hs.ground hl).2.1 e)
      simp only [Option.map, this.owns, this.borrow]
      exact ⟨this, hs, Grown.rfl⟩

/-- A new value for a kept variable. -/
theorem put_kept {x : String} {w : Val X} (hx : W.names.contains x = true) (hw : W.holds x w) {l : List (String × Val X)} (h : GroundEnv W l) {p} (e : find x l = some p) :
    ∃ l', inEnv p.1 (fun _ => .ok ((), w)) l = .ok ((), l') ∧ GroundEnv W l' ∧ l'.length = l.length := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨y, v⟩ := a; simp only [GroundEnv] at h
    simp only [find] at e; split at e
    · rename_i hy; subst hy; cases e
      refine ⟨(x, w) :: l, by simp [inEnv, Except.map], ⟨?_, h.2⟩, by simp⟩
      rcases h.1 with k | k
      · exact .inl ⟨k.1, k.2.1, k.2.2.1, hw⟩
      · have := World.names_of k.2.1; rw [hx] at this; cases this
    · obtain ⟨l', e1, e2, e3⟩ := ih h.2 e
      have := find_slot (k := p.1) (v := p.2) e
      refine ⟨(y, v) :: l', ?_, ⟨by rw [e3]; exact h.1, e2⟩, by simp [e3]⟩
      simp only [inEnv]; rw [ite_eq_right (by omega), e1]; rfl

/-! ### The end of a function -/

/-- If it ends, with or without `return`, its value has `Q` and the frames below are `s`. -/
def Ends (Q : Val X → Prop) (s : St X) : Out X (Val X) → Prop
  | .ok v t | .ret v t => Q v ∧ t.tail = s
  | _ => True

theorem frame_ends {Q : Val X → Prop} {f : Frame X} {m : M X (Val X)} {s : St X} (h : Ends Q s (m (f :: s))) : (∃ w, inFrame f m s = .no w) ∨ ∃ v, inFrame f m s = .ok v s ∧ Q v := by
  unfold inFrame
  revert h
  cases m (f :: s) with
  | ok v t => rintro ⟨h, rfl⟩; exact .inr ⟨v, rfl, h⟩
  | ret v t => rintro ⟨h, rfl⟩; exact .inr ⟨v, rfl, h⟩
  | _ => exact fun _ => .inl ⟨_, rfl⟩
theorem block_ends {Q : Val X → Prop} {m : M X (Val X)} {s t : St X} (h : Ends Q s (m t)) : Ends Q s (inBlock m t) := by
  have tl : ∀ (n : Nat) (u : St X), (trim n u).tail = u.tail := fun n u => by cases u <;> rfl
  unfold inBlock
  revert h
  cases m t with
  | ok v t => exact fun h => ⟨h.1, (tl _ _).trans h.2⟩
  | ret v t => exact fun h => ⟨h.1, (tl _ _).trans h.2⟩
  | _ => exact fun h => h
/-- In the ground the frames below stay. -/
theorem Post.ends {P Q : Val X → Prop} {t : St X} {o : Out X (Val X)} (h : Post W t P o) (ht : t.length = W.base + 1) (hp : ∀ v, P v → Q v) (hr : W.quiet = false → ∀ v, Fine W v → Q v) : Ends Q W.below o := by
  have low : ∀ u, Frames W u → Grown t u → u.tail = W.below := by
    intro u hu g
    cases u with
    | nil => exact hu.elim
    | cons f fs => exact (hu.ground (by have := g.1; simp at this; omega)).1
  cases o with
  | ok v u => exact ⟨hp v h.1, low u h.2.1 h.2.2⟩
  | ret v u =>
    refine ⟨hr ?_ v h.1.1, low u h.2.1 h.2.2⟩
    cases q : W.quiet
    · rfl
    · exact absurd ht (h.1.2 q)
  | _ => trivial

end PushProof
