import BlenderProof.Eval
import Init.Internal.Order

/-!
**More fuel changes no answer.** `BlenderProof.eval` stops with `tired` when its fuel is used up. Any other end of a run, a panic included, is its end with any larger number too.

`Flow` says that the selector came back for *some* fuel, and `SlotSpread` what it gives for fuel from 260 on. This makes them speak of one run.
-/
namespace LoadProof
open Bridge (Rs)
open Lean.Order
open BlenderProof
variable {X : Type} {α β γ : Type}

/-- `a ⊑ b`: `a` is `tired`, or they are the same. -/
instance : PartialOrder (Out X α) where
  rel a b := a = .no .tired ∨ a = b
  rel_refl := .inr rfl
  rel_trans := by rintro a b c (h | rfl) (h' | rfl) <;> simp_all
  rel_antisymm := by rintro a b (h | rfl) (h' | h') <;> simp_all
instance : PartialOrder (M X α) := inferInstanceAs (PartialOrder (St X → Out X α))

theorem le_def {m m' : M X α} : m ⊑ m' ↔ ∀ s, m s = .no .tired ∨ m s = m' s := Iff.rfl

instance : MonoBind (M X) where
  bind_mono_left {α β a₁ a₂ f} h s := by
    show M.bind a₁ f s = _ ∨ M.bind a₁ f s = M.bind a₂ f s
    unfold M.bind
    rcases h s with e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr rfl
  bind_mono_right {α β a f₁ f₂} h s := by
    show M.bind a f₁ s = _ ∨ M.bind a f₁ s = M.bind a f₂ s
    unfold M.bind
    cases a s <;> first | exact .inr rfl | exact h _ _

variable [PartialOrder γ]
@[partial_fixpoint_monotone] theorem mono_block (m : γ → M X α) (h : monotone m) : monotone fun x => inBlock (m x) := fun x y l s => by
  show inBlock (m x) s = _ ∨ inBlock (m x) s = inBlock (m y) s
  unfold inBlock; rcases h x y l s with e | e <;> rw [e] <;> first | exact .inl rfl | exact .inr rfl
@[partial_fixpoint_monotone] theorem mono_frame (f : Frame X) (m : γ → M X (Val X)) (h : monotone m) : monotone fun x => inFrame f (m x) := fun x y l s => by
  show inFrame f (m x) s = _ ∨ inFrame f (m x) s = inFrame f (m y) s
  unfold inFrame; rcases h x y l (f :: s) with e | e <;> rw [e] <;> first | exact .inl rfl | exact .inr rfl
@[partial_fixpoint_monotone] theorem mono_closure (l d : Nat) (b : List (String × Val X)) (m : γ → M X (Val X)) (h : monotone m) : monotone fun x => inClosure l d b (m x) := fun x y le s => by
  show inClosure l d b (m x) s = _ ∨ inClosure l d b (m x) s = inClosure l d b (m y) s
  unfold inClosure; dsimp only
  split
  · exact .inr rfl
  · rcases h x y le _ with e | e <;> rw [e] <;> first | exact .inl rfl | exact .inr rfl
@[partial_fixpoint_monotone] theorem mono_loop (l : List α) (m : γ → α → M X Unit) (h : monotone m) : monotone fun x => loop (m x) l := fun x y le => by
  induction l with
  | nil => exact fun s => .inr rfl
  | cons a as ih =>
    intro s
    show loop (m x) (a :: as) s = _ ∨ loop (m x) (a :: as) s = loop (m y) (a :: as) s
    unfold loop
    have b := mono_block (fun x => m x a) (fun x y l => h x y l a) x y le s
    rcases b with e | e <;> dsimp only at e <;> rw [e]
    · exact .inl rfl
    · split <;> first | exact .inr rfl | exact ih _
@[partial_fixpoint_monotone] theorem mono_while (r : γ → M X Bool) (a : γ → M X (Val X)) (h : monotone r) (h' : monotone a) : monotone fun x => whileOnce (r x) (a x) := fun x y le s => by
  show whileOnce (r x) (a x) s = _ ∨ whileOnce (r x) (a x) s = whileOnce (r y) (a y) s
  unfold whileOnce
  rcases mono_block r h x y le s with e | e <;> dsimp only at e <;> rw [e]
  · exact .inl rfl
  · split <;> first | exact .inr rfl | exact h' x y le _

/-- One step for each form, with `h` for the part that varies. -/
macro "mono" h:ident : tactic => `(tactic| repeat' first | assumption | exact $h | exact fun x y le => $h x y le _ | exact monotone_const _ | monotonicity | split)

/-- The same in an induction over what the function runs through. -/
macro "mono" h:ident ih:ident : tactic => `(tactic| repeat' first | exact $ih | exact $ih _ | assumption | exact $h | exact fun x y le => $h x y le _ | exact monotone_const _ | monotonicity | split)

/-! ### Function arguments -/

@[partial_fixpoint_monotone] theorem mono_mapM (l : List (Val X)) (f : γ → Val X → M X (Val X)) (h : monotone f) : monotone fun x => BlenderProof.mapM (f x) l := by
  induction l with
  | nil => unfold BlenderProof.mapM; mono h
  | cons v l ih => unfold BlenderProof.mapM; mono h ih
@[partial_fixpoint_monotone] theorem mono_split (l : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => BlenderProof.split (f x) l := by
  induction l with
  | nil => unfold BlenderProof.split; mono h
  | cons v l ih => unfold BlenderProof.split; mono h ih
@[partial_fixpoint_monotone] theorem mono_search (b : Bool) (l : List (Val X)) (n : Nat) (f : γ → Fun X) (h : monotone f) : monotone fun x => search (f x) b n l := by
  induction l generalizing n with
  | nil => unfold search; mono h
  | cons v l ih => unfold search; mono h ih
@[partial_fixpoint_monotone] theorem mono_first (l : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => pickFirst (f x) l := by
  induction l with
  | nil => unfold pickFirst; mono h
  | cons v l ih => unfold pickFirst; mono h ih
@[partial_fixpoint_monotone] theorem mono_findMap (l : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => findMap (f x) l := by
  induction l with
  | nil => unfold findMap; mono h
  | cons v l ih => unfold findMap; mono h ih
@[partial_fixpoint_monotone] theorem mono_whileTrue (l : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => whileTrue (f x) l := by
  induction l with
  | nil => unfold whileTrue; mono h
  | cons v l ih => unfold whileTrue; mono h ih
@[partial_fixpoint_monotone] theorem mono_insert (w : Val X) (l : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => insertBy (f x) w l := by
  induction l with
  | nil => unfold insertBy; mono h
  | cons v l ih => unfold insertBy; mono h ih
@[partial_fixpoint_monotone] theorem mono_sortBy (l acc : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => sortBy (f x) acc l := by
  induction l generalizing acc with
  | nil => unfold sortBy; mono h
  | cons v l ih => unfold sortBy; mono h ih
@[partial_fixpoint_monotone] theorem mono_sortKey (l : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => sortByKey (f x) l := by unfold sortByKey; mono h
@[partial_fixpoint_monotone] theorem mono_higher (m : String) (v : Val X) (as : List (Val X)) (f : γ → Fun X) (h : monotone f) : monotone fun x => higher m v (f x) as := by unfold higher; mono h

/-! ### Calls and places -/

@[partial_fixpoint_monotone] theorem mono_text (type file : String) (g : Rs) (vs : List (Val X)) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => runText (ev x) type file g vs := by unfold runText; mono h
@[partial_fixpoint_monotone] theorem mono_call (T : Texts) (R : Reads X) (ev : γ → Rs → M X (Val X)) (h : monotone ev) (g : String) (vs : List (Val X)) : monotone fun x => callFn T R (ev x) g vs := by unfold callFn; mono h
@[partial_fixpoint_monotone] theorem mono_apply (T : Texts) (R : Reads X) (ev : γ → Rs → M X (Val X)) (h : monotone ev) (g : Val X) (vs : List (Val X)) : monotone fun x => applyTo T R (ev x) g vs := by unfold applyTo; mono h
@[partial_fixpoint_monotone] theorem mono_applied (T : Texts) (R : Reads X) (ev : γ → Rs → M X (Val X)) (h : monotone ev) (g : Val X) : monotone fun x => applyTo T R (ev x) g := by unfold applyTo; mono h
@[partial_fixpoint_monotone] theorem mono_place (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => place (ev x) e := by
  induction e <;> (unfold place; repeat' first | (rename_i ih; exact ih) | (rename_i _ ih _; exact ih) | (rename_i ih _; exact ih) | assumption | exact fun x y le => h x y le _ | exact monotone_const _ | monotonicity | split)
@[partial_fixpoint_monotone] theorem mono_look (R : Reads X) (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => look R (ev x) e := by
  induction e <;> (unfold look; repeat' first | (rename_i ih; exact ih) | (rename_i _ ih _; exact ih) | (rename_i ih _; exact ih) | assumption | exact fun x y le => h x y le _ | exact monotone_const _ | monotonicity | split)
@[partial_fixpoint_monotone] theorem mono_pointer (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => pointer (ev x) e := by unfold pointer; mono h
@[partial_fixpoint_monotone] theorem mono_args (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => args (ev x) e := by
  induction e <;> (unfold args; repeat' first | (rename_i ih; exact ih) | (rename_i _ ih _; exact ih) | (rename_i ih _; exact ih) | assumption | exact fun x y le => h x y le _ | exact monotone_const _ | monotonicity | split)
@[partial_fixpoint_monotone] theorem mono_inits (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => inits (ev x) e := by
  suffices ∀ (n : Nat) (e : Rs), sizeOf e < n → monotone fun x => inits (ev x) e from this _ e (Nat.lt_succ_self _)
  intro n; induction n with
  | zero => intros; omega
  | succ n ih =>
    intro e small; unfold inits
    repeat' first | (refine ih _ ?_; simp at small ⊢; omega) | assumption | exact fun x y le => h x y le _ | exact monotone_const _ | monotonicity | split
@[partial_fixpoint_monotone] theorem mono_seq (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => seq (ev x) e := by
  suffices ∀ (n : Nat) (e : Rs), sizeOf e < n → monotone fun x => seq (ev x) e from this _ e (Nat.lt_succ_self _)
  intro n; induction n with
  | zero => intros; omega
  | succ n ih =>
    intro e small; unfold seq
    repeat' first | (refine ih _ ?_; simp at small ⊢; omega) | assumption | exact fun x y le => h x y le _ | exact monotone_const _ | monotonicity | split
@[partial_fixpoint_monotone] theorem mono_arms (e : Rs) (v : Val X) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => arms (ev x) e v := by
  suffices ∀ (n : Nat) (e : Rs) (v : Val X), sizeOf e < n → monotone fun x => arms (ev x) e v from this _ e v (Nat.lt_succ_self _)
  intro n; induction n with
  | zero => intros; omega
  | succ n ih =>
    intro e v small; unfold arms
    repeat' first | (refine ih _ _ ?_; simp at small ⊢; omega) | assumption | exact fun x y le => h x y le _ | exact monotone_const _ | monotonicity | split

/-! ### Methods and expressions -/

@[partial_fixpoint_monotone] theorem mono_writeWith (T : Texts) (R : Reads X) (m : String) (r : Ref) (g : Val X) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => writeWith T R (ev x) m r g := by unfold writeWith; mono h
@[partial_fixpoint_monotone] theorem mono_receiver (R : Reads X) (m : String) (e : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => receiver R (ev x) m e := by unfold receiver; mono h
@[partial_fixpoint_monotone] theorem mono_callText (e as : Rs) (v : Val X) (file : String) (g : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => callText (ev x) e as v file g := by unfold callText; mono h
@[partial_fixpoint_monotone] theorem mono_callOn (T : Texts) (R : Reads X) (e : Rs) (m : String) (as : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => callOn T R (ev x) e m as := by unfold callOn; mono h
@[partial_fixpoint_monotone] theorem mono_callMethod (T : Texts) (R : Reads X) (e : Rs) (m : String) (as : Rs) (ev : γ → Rs → M X (Val X)) (h : monotone ev) : monotone fun x => callMethod T R (ev x) e m as := by unfold callMethod; mono h
@[partial_fixpoint_monotone] theorem mono_constant (T : Texts) (R : Reads X) (p : String) (ev : γ → Rs → M X (Val X)) (go : monotone ev) : monotone fun x => BlenderProof.constant T R (ev x) p := by unfold BlenderProof.constant; mono go
theorem mono_stepCast (T : Texts) (R : Reads X) (a b : Rs) (ev : γ → Rs → M X (Val X)) (go : monotone ev) : monotone fun x => step T R (ev x) (.cast a b) := by
  cases b with
  | ty t as => cases as <;> (unfold step; dsimp only; mono go)
  | _ => exact monotone_const _
theorem mono_stepCall (T : Texts) (R : Reads X) (f as : Rs) (ev : γ → Rs → M X (Val X)) (go : monotone ev) : monotone fun x => step T R (ev x) (.call f as) := by
  cases f with
  | path p => unfold step; dsimp only; mono go
  | var f =>
    unfold step; dsimp only
    refine monotone_ite _ _ _ ?_ (monotone_ite _ _ _ ?_ ?_)
    · split
      · refine mono_while _ _ ?_ fun x y le => go x y le _
        mono go
      · exact monotone_const _
    · mono go
    · mono go
  | _ => exact monotone_const _
theorem mono_step (T : Texts) (R : Reads X) (e : Rs) (ev : γ → Rs → M X (Val X)) (go : monotone ev) : monotone fun x => step T R (ev x) e := by
  cases e with
  | cast a b => exact mono_stepCast T R a b ev go
  | call f as => exact mono_stepCall T R f as ev go
  | _ => unfold step; dsimp only; mono go

/-! ## The evaluator -/

theorem eval_more (T : Texts) (R : Reads X) (n : Nat) : eval T R n ⊑ eval T R (n+1) := by
  induction n with
  | zero => exact fun e s => .inl rfl
  | succ n ih => exact fun e => mono_step T R e id monotone_id _ _ ih
theorem eval_le (T : Texts) (R : Reads X) {n m : Nat} (h : n ≤ m) : eval T R n ⊑ eval T R m := by
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (eval_more T R _)

open ServerProof (FeedItem Query) in
/-- **If the text of the selector ends with some fuel, it ends in the same way with more.** -/
theorem selector_more (T : Texts) (R : Reads X) {n m : Nat} (h : n ≤ m) (q : Query X) (cs : List (FeedItem X)) {o : Selected X} (e : runSelector T R n q cs = .ok o) : runSelector T R m q cs = .ok o := by
  have run : monotone fun ev : Rs → M X (Val X) => (do
      let s ← runText ev "BlenderSelector" "selector" Src.newBlender []
      runText ev "BlenderSelector" "selector" Src.selectorRun [s, .query q, .list (cs.map (itemV R)), .tag "PipelineStage::Selector"] : M X (Val X)) := by repeat' monotonicity
  have le := run _ _ (eval_le T R h) []
  change runM T R n q cs [] = _ ∨ runM T R n q cs [] = runM T R m q cs [] at le
  unfold runSelector result at e ⊢
  rcases le with t | t
  · rw [t] at e; cases e
  · rw [← t]; exact e

open ServerProof (FeedItem Query) in
/-- **So the fuel does not matter**: two runs that come back give the same list. -/
theorem selector_same (T : Texts) (R : Reads X) {n m : Nat} (q : Query X) (cs : List (FeedItem X)) {o o' : Selected X} (e : runSelector T R n q cs = .ok o) (e' : runSelector T R m q cs = .ok o') : o = o' := by
  have a := selector_more T R (Nat.le_max_left n m) q cs e
  have b := selector_more T R (Nat.le_max_right n m) q cs e'
  rw [a] at b; injection b
end LoadProof
