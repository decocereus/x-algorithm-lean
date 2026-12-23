import PushProof.Stays

/-!
**A clean text makes no push item**: `eval_stays`. It holds for every expression, any fuel and any outside world that hands out only what it was given. The proof follows the evaluator form by form. A text
for the ground has to be `calm` besides.
-/
namespace PushProof
open BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} {W : World X}

/-- Every text but two is clean, and what a constant stands for is clean and calm. -/
structure Tidy (T : Texts) : Prop where
  function : ∀ {file f p}, T.function file f = some p → f ≠ pin → clean p.2 = true
  method : ∀ {type m p}, T.method type m = some p → m ≠ "select" → clean p.2 = true
  constant : ∀ {p e}, T.constant p = some e → clean e = true ∧ ∀ W : World X, W.calm e = true

/-- The names that the evaluator itself binds are free. -/
def World.Free (W : World X) : Prop := W.taken "" = false ∧ W.taken "&mut" = false
theorem World.names_of {W : World X} {x} (h : W.taken x = false) : W.names.contains x = false := by simp only [World.taken, Bool.or_eq_false_iff] at h; exact h.1

/-! ### Names -/

theorem suffix_ne (t : String) {a b : String} (h : (a.toList.reverse ++ t.toList.reverse).take 2 ≠ b.toList.reverse.take 2) : t ++ a ≠ b := by
  intro e; apply h
  have := congrArg (fun s : String => s.toList.reverse.take 2) e
  simpa [String.toList_append] using this
theorem named_pin {t n : String} (ht : t ≠ pin) (hn : n ≠ pin) : named t n ≠ pin := by
  unfold named
  repeat' split
  · exact ht
  all_goals first | exact hn | exact suffix_ne t (by simp)

theorem typeIn_pin (f : String) : typeIn f ≠ pin := by
  unfold typeIn; repeat' split
  all_goals simp
theorem typeOf_pin {v : Val X} (h : Fine W v) : typeOf v ≠ pin := by
  unfold typeOf; split
  · exact (show _ ≠ pin ∧ _ from h).1
  · exact h
  · simp

/-- A function value that the current frame may call: in the ground, only a closure of the ground. -/
def Callable (W : World X) (c : Bool) (f : Val X) : Prop := Fine W f ∧ (c = true → ∀ l d ps b, f = .clo l d ps b → l = W.base)

section
variable {T : Texts} {R : Reads X} (hT : Tidy (X := X) T) (H : Honest R) (hW : W.Free) {ev : Rs → M X (Val X)}
  (hev : ∀ (c : Bool) (e : Rs), clean e = true → (c = true → W.calm e = true) → Stays W c (Fine W) (ev e))
  (hclo : ∀ ps b s, ev (.clos ps b) s = .no .tired ∨ ev (.clos ps b) s = .ok (.clo s.tail.length (depth s) ps b) s)
  {c : Bool}
include hev

theorem stays_runText {type file : String} {f : Rs} {vs : List (Val X)} (ht : type ≠ pin) (hf : clean f = true) (h : Fines W vs) :
    Stays W c (Fine W) (runText ev type file f vs) := by
  unfold runText; split
  · split
    · rename_i env he
      exact stays_frame (f := ⟨env, type, file⟩) (params_fine _ h _ he) ht (hev _ _ hf (by simp))
    · exact stays_fails
  · exact stays_fails

include hT H

theorem stays_callFn {f : String} {vs : List (Val X)} (hf : f ≠ pin) (h : Fines W vs) : Stays W c (Fine W) (callFn T R ev f vs) := by
  unfold callFn
  refine stays_here.bind fun a ha => ?_
  dsimp only; split
  · rename_i e; exact stays_runText hev (typeIn_pin _) (hT.function e (named_pin ha hf)) h
  · exact stays_lift (function_fine H _ h)

theorem stays_applyTo {f : Val X} (hf : Callable W c f) : FunStays W c (applyTo T R ev f) := by
  intro vs h; unfold applyTo; split
  · rename_i l d ps b
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hf
    refine (stays_lift (binds_fine ps (c := (l = W.base : Bool)) h (by simpa using fun e => (h3 e).1))).bind fun a ha => ?_
    split
    · exact stays_closure h1 (fun e => h4 e _ _ _ _ rfl) (fun e => (h3 e).2.2) (ha _ rfl) (hev _ _ h2 (by simpa using fun e => (h3 e).2.1))
    · exact stays_fails
  · apply stays_ite
    · split
      · exact stays_pure (by simpa using h)
      · exact stays_fails
    · exact stays_callFn hT H hev hf.1 h
  · exact stays_fails

omit hT H

theorem stays_place {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c W.may (place ev e) := by
  induction e with
  | var x =>
    refine (stays_variable (x := x) (by simpa [World.calm] using hc)).bind fun a ha => ?_
    split
    · exact stays_pure (ha _ _ _ rfl).2
    · exact stays_pure (ha _ _ _ rfl).1
    · exact stays_fails
  | deref e ih => exact ih h hc
  | field e f ih => exact (ih h hc).bind fun r hr => stays_pure hr
  | index e i ih =>
    simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
    refine (ih h.1 fun e => (hc e).1).bind fun r hr => (hev c i h.2 fun e => (hc e).2).bind fun v _ => ?_
    split
    · exact stays_pure hr
    · exact stays_fails
  | _ => exact stays_fails

omit hev in
include H in
theorem stays_through (f : String) {v : Val X} (h : Fine W v) : Stays W c (Fine W) (through R f v) := by
  unfold through; split
  · exact (stays_lookAt h).bind fun v hv => (stays_lift (field_fine H f hv)).bind fun u hu => stays_pure (fine_borrow hu)
  · exact stays_lift (field_fine H f h)

include H in
theorem stays_look {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c (Fine W) (look R ev e) := by
  induction e with
  | var x =>
    refine (stays_variable (x := x) (by simpa [World.calm] using hc)).bind fun a ha => ?_
    split
    · exact stays_lookAt (ha _ _ _ rfl).2
    · exact stays_pure (ha _ _ _ rfl).2
    · exact (hev c _ h hc).bind fun v hv => stays_pure (fine_borrow hv)
  | deref e ih => exact ih h hc
  | addr e ih => exact ih h hc
  | field e f ih => exact (ih h hc).bind fun v hv => (stays_lift (field_fine H f hv)).bind fun a ha => stays_pure (fine_borrow ha)
  | index e i ih =>
    simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
    exact (ih h.1 fun e => (hc e).1).bind fun v hv => (hev c i h.2 fun e => (hc e).2).bind fun i _ => (stays_lift (index_fine i hv)).bind fun a ha => stays_pure (fine_borrow ha)
  | _ => exact (hev c _ h hc).bind fun v hv => stays_pure (fine_borrow hv)

include hW in
theorem stays_pointer {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c W.may (pointer ev e) := by
  unfold pointer; apply stays_ite
  · exact stays_place hev h hc
  · refine (hev c e h hc).bind fun v hv => (stays_push ?_).bind fun _ _ => (stays_variable fun _ => World.names_of hW.2).bind fun a ha => ?_
    · intro p m; simp only [List.mem_singleton] at m; subst m; exact ⟨hv, fun _ => hW.2⟩
    · split
      · exact stays_pure (ha _ _ _ rfl).1
      · exact stays_fails

theorem stays_args {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c (Fines W) (args ev e) := by
  induction e with
  | nil => exact stays_pure (by simp)
  | cons e r _ ih =>
    simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
    exact (hev c e h.1 fun e => (hc e).1).bind fun v hv => (ih h.2 fun e => (hc e).2).bind fun vs hvs => stays_pure (by simp [hv, hvs])
  | _ => exact stays_fails

omit hev in
include hclo in
theorem closure_here (ps b : Rs) : Stays W true (fun v => ∃ d ps b, v = .clo W.base d ps b) (ev (.clos ps b)) := by
  intro s hs hc
  rcases hclo ps b s with e | e <;> rw [e]
  · trivial
  · have := hc.1 rfl
    exact ⟨⟨_, _, _, by rw [show s.tail.length = W.base by simp [this]]⟩, hs, Grown.rfl⟩

include hclo in
/-- The arguments of a method that takes a function. -/
theorem stays_args_last {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) (last : c = true → closes e = true) :
    Stays W c (fun vs => ∀ p, lastFn vs = some p → Fines W p.1 ∧ Callable W c p.2) (args ev e) := by
  cases c with
  | false =>
    refine (stays_args hev h hc).mono fun vs hvs p e => ?_
    unfold lastFn at e; split at e <;> cases e <;> simp_all [Callable]
  | true =>
    replace last := last rfl; replace hc := hc rfl
    unfold closes at last; split at last
    · rename_i ps b
      have h1 := (hev true _ (by simpa [clean] using h) (by simpa [World.calm] using hc)).both (closure_here hclo ps b)
      refine h1.bind fun v hv => (stays_pure (P := fun vs => vs = []) rfl).bind fun vs e => stays_pure ?_
      subst e; rintro _ ⟨⟩
      obtain ⟨hv, d, ps', b', rfl⟩ := hv
      exact ⟨by simp, hv, by rintro - _ _ _ _ ⟨⟩; rfl⟩
    · rename_i e ps b
      simp only [clean, Bool.and_eq_true, Bool.and_true] at h; simp only [World.calm, Bool.and_eq_true, Bool.and_true] at hc
      have h1 := (hev true (.clos ps b) (by simpa [clean] using h.2) (by simpa [World.calm] using hc.2)).both (closure_here hclo ps b)
      refine (hev true e h.1 fun _ => hc.1).bind fun u hu => ?_
      refine Stays.bind (P := fun vs => ∃ v, vs = [v] ∧ Callable W true v) (h1.bind fun v hv => (stays_pure (P := fun vs => vs = []) rfl).bind fun vs e => stays_pure ?_)
        fun vs hvs => stays_pure ?_
      · subst e
        obtain ⟨hv, d, ps', b', rfl⟩ := hv
        exact ⟨_, rfl, hv, by rintro - _ _ _ _ ⟨⟩; rfl⟩
      · obtain ⟨v, rfl, hv⟩ := hvs
        rintro _ ⟨⟩; exact ⟨by simpa using hu, hv⟩
    · cases last

theorem stays_inits {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c (FineFields W) (inits ev e) := by
  induction e with
  | nil => exact stays_pure (by simp)
  | cons e r _ ih =>
    simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
    cases e with
    | init f e => exact (hev c e h.1 fun e => (hc e).1).bind fun v hv => (ih h.2 fun e => (hc e).2).bind fun vs hvs => stays_pure (by simp [hv, hvs])
    | _ => exact stays_fails
  | _ => exact stays_fails

theorem stays_seq {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c (Fine W) (seq ev e) := by
  induction e with
  | nil => exact stays_pure (by simp)
  | cons e r _ ih =>
    simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
    have h1 := hev c e h.1 fun e => (hc e).1
    have h2 := ih h.2 fun e => (hc e).2
    unfold seq; split
    · simp_all
    · rename_i h; cases h; exact h1
    · rename_i h; cases h; exact h1.bind fun _ _ => h2
    · exact stays_fails
  | _ => exact stays_fails

/-- One arm of a `match`, and the arms after it. -/
theorem stays_arm {p g b r : Rs} {v : Val X} (hv : Fine W v) (hp : c = true → W.binds p = true) (hg : clean g = true) (cg : c = true → W.calm g = true)
    (hb : ∀ e, bindPat p v = .ok (some e) → Bound W c e → Stays W c (Fine W) (inBlock do push e; ev b)) (hr : Stays W c (Fine W) (arms ev r v)) :
    Stays W c (Fine W) (arms ev (.cons (.arm p g b) r) v) := by
  unfold arms
  refine (stays_lift (bind_fine p (fine_borrow hv) hp)).bind fun a ha => ?_
  split
  · exact hr
  · rename_i e
    have rest : ∀ yes : Bool, Stays W c (Fine W) (if yes then do
          match ← lift (bindPat p v) with
          | .some e => inBlock do push e; ev b
          | .none => stuck
        else arms ev r v) := by
      intro yes; apply stays_ite
      · have h1 := bind_fine p hv hp
        cases e : bindPat p v with
        | error => exact stays_fails.bind (P := fun _ => False) fun _ f => f.elim
        | ok a =>
          refine (stays_pure (P := fun x => x = a) rfl).bind ?_
          rintro _ rfl
          split
          · exact hb _ e (h1 _ e _ rfl)
          · exact stays_fails
      · exact hr
    dsimp only; apply stays_ite
    · exact (stays_pure (P := fun _ => True) trivial).bind fun yes _ => rest yes
    · exact (stays_block ((stays_push (ha _ rfl)).bind fun _ _ => (hev c g hg cg).bind fun a _ => stays_truth)).bind fun yes _ => rest yes
theorem stays_arms {as : Rs} {v : Val X} (h : clean as = true) (hc : c = true → W.calm as = true) (hv : Fine W v) : Stays W c (Fine W) (arms ev as v) := by
  induction as with
  | cons a r _ ih =>
    simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
    cases a with
    | arm p g b =>
      simp only [clean, Bool.and_eq_true] at h; simp only [World.calm, Bool.and_eq_true] at hc
      exact stays_arm hev hv (fun e => (hc e).1.1.1) h.1.1 (fun e => (hc e).1.1.2)
        (fun e _ he => stays_block ((stays_push he).bind fun _ _ => hev c b h.1.2 fun e => (hc e).1.2)) (ih h.2 fun e => (hc e).2)
    | _ => exact stays_fails
  | _ => exact stays_fails

include H in
theorem stays_receiver (m : String) {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c (Fine W) (receiver R ev m e) := by
  unfold receiver; exact stays_ite (stays_look H hev h hc) (hev c e h hc)

include hT H

theorem stays_writeWith (m : String) {r : Ref} (hr : W.may r) {f : Val X} (h : Callable W c f) : Stays W c (Fine W) (writeWith T R ev m r f) := by
  have hf := stays_applyTo hT H hev h
  unfold writeWith
  refine (stays_take hr).bind fun v hv => ?_
  split
  · rename_i l; have hl : Fines W l := by simpa using hv
    repeat' apply stays_ite
    · exact (stays_sortBy hf (by simp) hl).bind fun l hl => (stays_put hr (by simpa using hl)).bind fun _ _ => stays_pure (by simp)
    · exact (stays_sortByKey hf hl).bind fun l hl => (stays_put hr (by simpa using hl)).bind fun _ _ => stays_pure (by simp)
    · exact (stays_split hf hl).bind fun l hl => (stays_put hr (by simpa using hl.1)).bind fun _ _ => stays_pure (by simp)
    · exact stays_fails
  · apply stays_ite
    · exact (stays_put hr hv).bind fun _ _ => stays_pure (fine_borrow (by simpa using hv))
    · exact stays_fails
  · apply stays_ite
    · exact (hf [] (by simp)).bind fun v hv => (stays_put hr (by simpa using hv)).bind fun _ _ => stays_pure (fine_borrow hv)
    · exact stays_fails
  · exact stays_fails

omit hT H in
theorem stays_callText {e as : Rs} {v : Val X} {file : String} {text : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) (ha : clean as = true) (ca : c = true → W.calm as = true)
    (ht : clean text = true) (hv : Fine W v) : Stays W c (Fine W) (callText ev e as v file text) := by
  have last : ∀ s : Val X, Fine W s → Stays W c (Fine W) (do let vs ← args ev as; runText ev (typeOf v) file text (s :: vs)) := fun s hs =>
    (stays_args hev ha ca).bind fun vs hvs => stays_runText hev (typeOf_pin hv) ht (by simp [hs, hvs])
  unfold callText
  dsimp only; split
  · exact ((stays_place hev h hc).bind fun r hr => stays_pure (P := Fine W) (show Fine W (.ref r) from hr)).bind last
  · exact last v hv
  · exact (hev c e h hc).bind last

include hclo
theorem stays_callOn {e : Rs} {m : String} {as : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) (ha : clean as = true) (ca : c = true → W.calm as = true)
    (hm : m ≠ "select") (cm : c = true → takesFn m = true → closes as = true) : Stays W c (Fine W) (callOn T R ev e m as) := by
  unfold callOn
  refine (stays_receiver H hev m h hc).bind fun v hv => ?_
  by_cases t : takesFn m = true
  · refine (stays_args_last hev hclo ha ca fun e => cm e t).bind fun vs hvs => ?_
    rw [ite_eq_left t]; split
    · rename_i e; have := hvs _ e; exact stays_higher (stays_applyTo hT H hev this.2) m hv this.1
    · exact stays_fails
  · refine (stays_args hev ha ca).bind fun vs hvs => ?_
    rw [ite_eq_right t]; split
    · rename_i e; exact stays_runText hev (typeOf_pin hv) (hT.method e hm) (by simp [hv, hvs])
    · exact stays_lift (method_fine H m hv hvs)

include hW
theorem stays_callMethod {e : Rs} {m : String} {as : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) (ha : clean as = true) (ca : c = true → W.calm as = true)
    (hm : m ≠ "select") (cm : c = true → closes as = true ∨ (takesFn m = false ∧ writesWith m = false)) : Stays W c (Fine W) (callMethod T R ev e m as) := by
  have ha' := stays_args (c := c) hev ha ca
  have hp := stays_place (c := c) hev h hc
  have on := stays_callOn (c := c) hT H hev hclo h hc ha ca hm fun e t => (cm e).elim id fun n => by rw [t] at n; simp at n
  unfold callMethod
  refine stays_ite ?_ (stays_ite ?_ (stays_ite ?_ (stays_ite ?_ ?_)))
  · exact ha'.bind fun _ _ => stays_pure (by simp)
  · refine hp.bind fun r hr => (stays_lookAt hr).bind fun v _ => ?_
    split
    · exact stays_pure (by simp only [Fine, pointers]; exact fines_map fun i _ => hr)
    · exact stays_fails
  · refine hp.bind fun r hr => ha'.bind fun vs _ => (stays_lookAt hr).bind fun v _ => ?_
    split
    · refine stays_pure ?_; split
      · exact hr
      · simp
    · exact stays_fails
  · refine (stays_pointer hW hev h hc).bind fun r hr => ha'.bind fun vs hvs => (stays_take hr).bind fun v hv => ?_
    exact (stays_lift (write_fine m hv hvs)).bind fun p hp => (stays_put hr hp.2).bind fun _ _ => stays_pure hp.1
  · by_cases w : writesWith m = true
    · rw [ite_eq_left w]
      refine (stays_pointer hW hev h hc).bind fun r hr => ?_
      refine (stays_args_last hev hclo ha ca fun e => (cm e).elim id fun n => by rw [w] at n; simp at n).bind fun vs hvs => ?_
      split
      · exact stays_writeWith hT H hev m hr (hvs _ rfl).2
      · exact stays_fails
    · rw [ite_eq_right w]
      apply stays_ite
      · refine (stays_look H hev h hc).bind fun v hv => ?_
        split
        · rename_i e; exact stays_callText hev h hc ha ca (hT.method e hm) hv
        · exact on
      · exact on

omit hW hclo H
theorem stays_constant {p : String} (hp : p ≠ pin) : Stays W c (Fine W) (constant T R ev p) := by
  unfold constant
  refine stays_here.bind fun h hh => ?_
  repeat' apply stays_ite
  · exact stays_pure (by simp)
  · exact stays_pure (by simp)
  · split
    · rename_i t _ e he
      have := hT.constant he
      refine (hev c e (this.1) fun _ => this.2 W).bind fun v hv => ?_
      apply stays_ite
      · exact stays_lift (cast_fine R _ v)
      · exact stays_pure hv
    · rename_i he; have := hT.constant he; exact hev c _ this.1 fun _ => this.2 W
    · exact stays_fails
    · exact stays_pure (named_pin hh hp)

omit hev hT in
theorem others_fine {vs : List (String × Val X)} {v : Val X} (h : Fine W v) : FineFields W (others vs v) := by
  unfold others; split
  · exact fields_sub (fun p m => (List.mem_filter.1 m).1) (show _ ≠ pin ∧ _ from h).2
  · simp

include H hW hclo
theorem step_stays {e : Rs} (h : clean e = true) (hc : c = true → W.calm e = true) : Stays W c (Fine W) (step T R ev e) := by
  revert h hc
  fun_cases step T R ev e <;> intro h hc
  all_goals (try simp only [clean, Bool.and_eq_true, bne_iff_ne] at h) <;> (try simp only [World.calm, Bool.and_eq_true] at hc)
  case case1 => exact stays_pure (by simp)
  case case2 => exact stays_pure (by simp)
  case case3 => exact stays_pure (by simp)
  case case4 => exact stays_pure (by simp)
  case case5 => exact (stays_args hev h hc).bind fun vs hvs => stays_pure (by split; simp; simpa using hvs)
  case case6 => exact (stays_args hev h hc).bind fun vs hvs => stays_pure (by simpa using hvs)
  case case7 =>
    refine (hev c _ h.1 fun e => (hc e).1).bind fun v hv => (stays_lift (copy_fine hv)).bind fun v hv => (hev c _ h.2 fun e => (hc e).2).bind fun n _ => ?_
    split
    · refine stays_pure ?_; simp only [Fine]
      exact fines_map fun a m => fine_borrow (List.eq_of_mem_replicate m ▸ hv)
    · exact stays_fails
  case case8 =>
    refine (stays_variable (by simpa using hc)).bind fun a ha => ?_
    split
    · exact stays_take (ha _ _ _ rfl).1
    · exact stays_pure (ha _ _ _ rfl).2
    · exact stays_pure h
  case case9 => exact stays_constant hT hev h.2
  case case10 => exact stays_look H hev h hc
  case case11 => exact (stays_pointer hW hev h hc).bind fun r hr => stays_pure hr
  case case12 => exact stays_look H hev h hc
  case case13 => exact (hev c _ h hc).bind fun v hv => stays_through H _ hv
  case case14 => exact stays_look H hev (by simpa [clean] using h) (by simpa [World.calm] using hc)
  case case15 => exact (hev c _ h hc).bind fun v _ => stays_truth.bind fun b _ => stays_pure (by simp)
  case case16 => exact (hev c _ h.1 fun e => (hc e).1).bind fun v _ => stays_truth.bind fun b _ => stays_ite (hev c _ h.2 fun e => (hc e).2) (stays_pure (by simp))
  case case17 => exact (hev c _ h.1 fun e => (hc e).1).bind fun v _ => stays_truth.bind fun b _ => stays_ite (stays_pure (by simp)) (hev c _ h.2 fun e => (hc e).2)
  case case18 => exact (hev c _ h.1 fun e => (hc e).1).bind fun v _ => (hev c _ h.2 fun e => (hc e).2).bind fun u _ => stays_lift (binary_fine R _ _ _)
  case case19 => exact (hev c _ h hc).bind fun v _ => stays_lift (cast_fine R _ v)
  case case20 =>
    refine (hev c _ h fun e => (hc e).2).bind fun v hv => ?_
    split
    · exact stays_pure (by simpa using hv)
    · exact stays_early (by simp) fun e => by simpa using (hc e).1
    · exact stays_fails
  case case21 => exact (hev c _ h.2 fun e => (hc e).2).bind fun v hv => stays_pure (by simp [hv])
  case case22 => exact (hev c _ h.1 fun e => (hc e).1).bind fun v hv => stays_pure (by simp [hv])
  case case23 => exact (hev c _ h.1 fun e => (hc e).1).bind fun v hv => (hev c _ h.2 fun e => (hc e).2).bind fun u hu => stays_pure (by simp [hv, hu])
  case case24 =>
    refine stays_here.bind fun a ha => ?_
    have hn := named_pin ha h.1.1
    dsimp only; apply stays_ite
    · exact stays_fails
    · refine (stays_inits hev h.1.2 fun e => (hc e).1).bind fun vs hvs => ?_
      apply stays_ite
      · exact stays_pure ⟨hn, hvs⟩
      · exact (hev c _ h.2 fun e => (hc e).2).bind fun v hv => stays_pure ⟨hn, fields_append.2 ⟨hvs, others_fine hv⟩⟩
  case case25 =>
    intro s hs hm
    refine ⟨?_, hs, Grown.rfl⟩
    have hl := hs.length
    refine ⟨by simp; omega, h, fun e => ?_⟩
    have ct : c = true := hm.2 (by simp at e; omega)
    refine ⟨(hc ct).1, (hc ct).2, ?_⟩
    cases s with
    | nil => exact hs.elim
    | cons f fs => exact (hs.ground (by simpa using e)).2.2
  case case26 =>
    refine (stays_args hev h.2 hc).bind fun vs hvs => stays_ite ?_ (stays_pure ⟨fun e => absurd e h.1.1, hvs⟩)
    split
    · exact stays_pure (by simpa using hvs)
    · exact stays_fails
  case case27 =>
    refine stays_while ((hev c _ h.2.1 fun e => (hc e).2.1).bind fun v _ => stays_truth.bind fun b _ => ?_) (hev c _ (by simp [clean, h]) fun e => by simp [World.calm, hc e])
    apply stays_ite
    · exact (hev c _ h.2.2.1 fun e => (hc e).2.2.1).bind fun _ _ => stays_pure trivial
    · exact stays_pure trivial
  case case28 => exact stays_fails
  case case29 =>
    refine (stays_args hev h.2 fun e => (hc e).2).bind fun vs hvs => ?_
    split
    · exact stays_pure (by simp_all)
    · exact stays_fails
  case case30 f as hw he =>
    have ha := stays_args (c := c) hev h.2 fun e => (hc e).2
    cases c with
    | true =>
      have hf : W.calls.contains f = true := by have := (hc rfl).1; simp_all
      refine (stays_callee hf).bind ?_
      rintro _ rfl
      exact ha.bind fun vs hvs => stays_callFn hT H hev h.1 hvs
    | false =>
      refine (stays_variable (by simp)).bind fun a hk => ha.bind fun vs hvs => ?_
      split
      · exact (stays_lookAt (hk _ _ _ rfl).2).bind fun g hg => stays_applyTo hT H hev ⟨hg, by simp⟩ vs hvs
      · exact stays_applyTo hT H hev ⟨(hk _ _ _ rfl).2, by simp⟩ vs hvs
      · exact stays_callFn hT H hev h.1 hvs
  case case31 =>
    refine stays_callMethod hT H hW hev hclo h.1.2 (fun e => (hc e).1.1) h.2 (fun e => (hc e).1.2) h.1.1 fun e => ?_
    have := (hc e).2; simp at this; exact this
  case case32 =>
    refine (stays_push ?_).bind fun _ _ => stays_pure (by simp)
    intro p m; simp only [List.mem_singleton] at m; subst m
    refine ⟨by simp, fun e => ?_⟩
    have := (hc e).1.1
    dsimp only; unfold nameOf; split
    · simpa [World.binds] using this
    · exact hW.1
  case case33 =>
    refine (hev c _ h.1 fun e => (hc e).1.2).bind fun v hv => (stays_lift (bind_fine _ hv fun e => (hc e).1.1)).bind fun a ha => ?_
    split
    · exact (stays_push (ha _ rfl)).bind fun _ _ => stays_pure (by simp)
    · exact (hev c _ h.2 fun e => (hc e).2).bind fun _ _ => stays_fails
  case case34 => exact (hev c _ h hc).bind fun v _ => stays_pure (by simp)
  case case35 => exact stays_block (stays_seq hev h hc)
  case case36 =>
    refine (hev c _ h fun e => (hc e).2).bind fun v hv => (stays_lift (bind_fine _ hv fun e => (hc e).1)).bind fun a ha => ?_
    split
    · exact (stays_push (ha _ rfl)).bind fun _ _ => stays_pure (by simp)
    · exact stays_pure (by simp)
  case case37 =>
    exact stays_block ((hev c _ h.1.1 fun e => (hc e).1.1).bind fun v _ => stays_truth.bind fun b _ => stays_ite (hev c _ h.1.2 fun e => (hc e).1.2) (hev c _ h.2 fun e => (hc e).2))
  case case38 => exact (hev c _ h.1 fun e => (hc e).1).bind fun v hv => stays_arms hev h.2 (fun e => (hc e).2) hv
  case case39 =>
    exact (hev c _ h.2 fun e => (hc e).2).bind fun v hv => (stays_place hev h.1 fun e => (hc e).1).bind fun r hr => (stays_put hr hv).bind fun _ _ => stays_pure (by simp)
  case case40 =>
    refine (hev c _ h.2 fun e => (hc e).2).bind fun v _ => (stays_place hev h.1 fun e => (hc e).1).bind fun r hr => (stays_lookAt hr).bind fun u _ => ?_
    exact (stays_lift (binary_fine R _ u v)).bind fun x hx => (stays_put hr hx).bind fun _ _ => stays_pure (by simp)
  case case41 => intro s hs _; exact ⟨hs, Grown.rfl⟩
  case case42 => intro s hs _; exact ⟨hs, Grown.rfl⟩
  case case43 => exact (hev c _ h fun e => (hc e).2).bind fun v hv => stays_early hv fun e => by simpa using (hc e).1
  case case44 =>
    refine (hev c _ h.1 fun e => (hc e).1.2).bind fun v hv => ?_
    split
    · rename_i l hl
      have hl := items_fine hl hv
      refine stays_loop fun v m => Stays.bind (P := fun _ => True) ?_ fun _ _ => (hev c _ h.2 fun e => (hc e).2).bind fun _ _ => stays_pure trivial
      refine (stays_lift (bind_fine _ (fines_iff.1 hl v m) fun e => (hc e).1.1)).bind fun a ha => ?_
      split
      · exact stays_push (ha _ rfl)
      · exact stays_fails
    · exact stays_fails
  all_goals exact stays_fails
end

theorem eval_clos (T : Texts) (R : Reads X) (n : Nat) (ps b : Rs) (s : St X) :
    eval T R n (.clos ps b) s = .no .tired ∨ eval T R n (.clos ps b) s = .ok (.clo s.tail.length (depth s) ps b) s := by
  cases n with
  | zero => exact .inl rfl
  | succ n => exact .inr rfl

/-- **A clean text makes no push item, and leaves what is kept.** -/
theorem eval_stays {T : Texts} {R : Reads X} (hT : Tidy (X := X) T) (H : Honest R) (hW : W.Free) (n : Nat) (c : Bool) (e : Rs) (h : clean e = true) (hc : c = true → W.calm e = true) :
    Stays W c (Fine W) (eval T R n e) := by
  induction n generalizing c e with
  | zero => exact stays_fails
  | succ n ih => exact step_stays hT H hW ih (eval_clos T R n) h hc

/-! ## The texts of the release -/

theorem published_tidy : Tidy (X := X) published where
  function := by
    intro file f p h hf
    simp only [published] at h
    unfold functions at h; split at h
    case h_5 => exact absurd rfl hf
    all_goals (try (repeat' split at h))
    all_goals first | (cases h; rfl) | cases h
  method := by
    intro type m p h hm
    simp only [published] at h
    unfold methods at h; dsimp only at h; split at h
    case h_1 => rw [ite_eq_right hm] at h; cases h
    all_goals (repeat' split at h)
    all_goals first | (cases h; rfl) | cases h
  constant := by
    intro p e h
    simp only [published] at h
    unfold constants at h; split at h <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩

end PushProof
