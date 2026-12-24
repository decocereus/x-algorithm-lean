import WiringProof.Runner

/-!
Two runs of one parsed runner, over two kinds of posts.

`PhoenixSelectionProof` runs `execute_stages` on the values of `Bridge`, which have every field of a post. The server of `ForYouPath` runs the same text on `Entry.Candidate`, which has only the fields that
reach the response. No function leads from the second kind to the first, because a filter may read a field that the second kind does not have. So the two runs cannot be one run, and that they agree
is not something to assume. This file has what is needed to derive it, one call at a time.

`Sim T R m' m` says: at two moments that belong together, if `m` comes back, then so does `m'`, their answers are related by `R`, and the moments after them belong together. It goes in one direction only. Of a
call of `m` that panics or never ends it says nothing.
-/
namespace PhoenixToFeedProof
open StageProof
open WiringProof (Built)
variable {Q' C' Q C : Type} {α' α β' β : Type}

/-! ## Moments -/

/-- **Two calls that the runner itself makes at the same place**: they have one name, and neither runs a source. The runs of the sources are made by the join and not by the runner. -/
def Plain (e' : Event Q' C' Built) (e : Event Q C Built) : Prop :=
  e'.name = e.name ∧ (e.name = "run" → (∀ k, e'.who ≠ .comp .source k) ∧ ∀ k, e.who ≠ .comp .source k)

/-- Which moments of the two runs belong together. A call of the runner on both sides keeps that. So `same` can say what the cells of the two sides hold, which the calls of the components change. -/
structure Moments (Q' C' Q C : Type) where
  same : Trace Q' C' Built → Trace Q C Built → Prop
  next : ∀ {h' h} e' e, same h' h → Plain e' e → same (h' ++ [e']) (h ++ [e])

/-- Moments that carry no information. -/
def Moments.any : Moments Q' C' Q C := ⟨fun _ _ => True, fun _ _ _ _ => trivial⟩

/-- **If `m` comes back then `m'` does, with a related answer.** -/
def Sim (T : Moments Q' C' Q C) (R : α' → α → Prop) (m' : M Q' C' Built α') (m : M Q C Built α) : Prop :=
  ∀ h' h, T.same h' h → ∀ a t, m h = .ok a t → ∃ a' t', m' h' = .ok a' t' ∧ R a' a ∧ T.same (h' ++ t') (h ++ t)

/-- For the calls of the runner that are written out. -/
macro "runner_call" : tactic => `(tactic| first
  | exact ⟨rfl, fun n => absurd n (by simp)⟩
  | exact ⟨rfl, fun n => absurd n (by decide)⟩
  | exact ⟨rfl, fun _ => ⟨fun _ x => by first | cases x | simp at x, fun _ x => by first | cases x | simp at x⟩⟩)

/-! ## Rules -/

section
variable {T : Moments Q' C' Q C}

theorem Sim.pure {R : α' → α → Prop} {a' : α'} {a : α} (r : R a' a) : Sim T R (Pure.pure a' : M Q' C' Built α') (Pure.pure a : M Q C Built α) := by
  intro h' h s b t e
  have e : (Out.ok a [] : Out Q C Built α) = .ok b t := e
  injection e with e1 e2
  subst e1 e2
  exact ⟨a', [], rfl, r, by simpa only [List.append_nil] using s⟩

theorem Sim.bind {R : α' → α → Prop} {P : β' → β → Prop} {m' : M Q' C' Built α'} {m : M Q C Built α} {f' : α' → M Q' C' Built β'} {f : α → M Q C Built β} (x : Sim T R m' m)
    (y : ∀ a' a, R a' a → Sim T P (f' a') (f a)) : Sim T P (m' >>= f') (m >>= f) := by
  intro h' h s b t e
  rw [bind_def, M.bind] at e
  cases c : m h with
  | ok a u =>
    rw [c] at e
    simp only at e
    cases d : f a (h ++ u) with
    | ok b₁ v =>
      rw [d] at e
      injection e with e1 e2
      subst e1 e2
      obtain ⟨a', u', c', r, s₁⟩ := x h' h s a u c
      obtain ⟨b', v', d', p, s₂⟩ := y a' a r _ _ s₁ _ _ d
      exact ⟨b', u' ++ v', run_bind c' d', p, by simpa only [List.append_assoc] using s₂⟩
    | _ => rw [d] at e; cases e
  | _ => rw [c] at e; cases e

theorem Sim.call {R : α' → α → Prop} {m' : M Q' C' Built α'} {m : M Q C Built α} (e' : Event Q' C' Built) (e : Event Q C Built) (x : Sim T R m' m) (p : Plain e' e) :
    Sim T R (StageProof.call e' m') (StageProof.call e m) := by
  intro h' h s a t d
  unfold StageProof.call at d
  cases c : m (h ++ [e]) with
  | ok b u =>
    rw [c] at d
    injection d with d1 d2
    subst d1 d2
    obtain ⟨a', t', c', r, s'⟩ := x _ _ (T.next e' e s p) b u c
    exact ⟨a', e' :: t', run_call e' c', r, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using s'⟩
  | _ => rw [c] at d; cases d

theorem Sim.imp {R P : α' → α → Prop} {m' : M Q' C' Built α'} {m : M Q C Built α} (x : Sim T R m' m) (i : ∀ a' a, R a' a → P a' a) : Sim T P m' m := by
  intro h' h s a t e
  obtain ⟨a', t', c, r, s'⟩ := x h' h s a t e
  exact ⟨a', t', c, i _ _ r, s'⟩

/-- A getter gives a known value on both sides. -/
theorem Sim.getter {P : β' → β → Prop} {e' : Event Q' C' Built} {e : Event Q C Built} (a' : α') (a : α) {f' : α' → M Q' C' Built β'} {f : α → M Q C Built β} (p : Plain e' e)
    (x : Sim T P (f' a') (f a)) : Sim T P (StageProof.call e' (Pure.pure a') >>= f') (StageProof.call e (Pure.pure a) >>= f) := by
  refine Sim.bind (R := fun b' b => b' = a' ∧ b = a) (Sim.call e' e (Sim.pure ⟨rfl, rfl⟩) p) fun b' b r => ?_
  obtain ⟨r1, r2⟩ := r
  subst r1 r2
  exact x

/-- Both sides ask the same component whether it is on, and the live side answers with `b`. So the other one does too. -/
theorem Sim.known {m' : M Q' C' Built Bool} {m : M Q C Built Bool} {b : Bool} (x : Sim T Eq m' m) (g : RunnerProof.Gives m b) : Sim T (fun a' a => a' = b ∧ a = b) m' m := by
  intro h' h s a t e
  obtain ⟨a', t', c, r, s'⟩ := x h' h s a t e
  have i : a = b := g h a t e
  exact ⟨a', t', c, ⟨r.trans i, i⟩, s'⟩

theorem Sim.keep {f' : Built → M Q' C' Built Bool} {f : Built → M Q C Built Bool} {b : Built → Bool} (ks : List Built) (x : ∀ k ∈ ks, Sim T (fun a' a => a' = b k ∧ a = b k) (f' k) (f k)) :
    Sim T (fun a' a => a' = ks.filter b ∧ a = ks.filter b) (StageProof.keep f' ks) (StageProof.keep f ks) := by
  induction ks with
  | nil => exact Sim.pure ⟨rfl, rfl⟩
  | cons k ks ih =>
    refine Sim.bind (x k (List.mem_cons_self ..)) fun a' a r => ?_
    refine Sim.bind (ih fun j m => x j (List.mem_cons_of_mem _ m)) fun _ _ r' => ?_
    obtain ⟨r1, r2⟩ := r
    obtain ⟨r3, r4⟩ := r'
    subst r1 r2 r3 r4
    refine Sim.pure ?_
    rw [List.filter_cons]
    exact ⟨rfl, rfl⟩

/-- **A loop over components.** `R left` relates what the two sides hold when the components `left` are still to run. -/
theorem Sim.foldlM {R : List Built → β' → β → Prop} {g' : β' → Built → M Q' C' Built β'} {g : β → Built → M Q C Built β} (ks : List Built)
    (x : ∀ k left b' b, k ∈ ks → R (k :: left) b' b → Sim T (R left) (g' b' k) (g b k)) (b' : β') (b : β) (r : R ks b' b) : Sim T (R []) (ks.foldlM g' b') (ks.foldlM g b) := by
  induction ks generalizing b' b with
  | nil => exact Sim.pure r
  | cons k ks ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact Sim.bind (x k ks b' b (List.mem_cons_self ..) r) fun c' c r => ih (fun j left d' d m => x j left d' d (List.mem_cons_of_mem _ m)) c' c r
end

/-- What came out of a mapped computation. -/
theorem of_map {f : α → β} {m : M Q C Built α} {h t : Trace Q C Built} {b : β} (e : (f <$> m) h = .ok b t) : ∃ a, m h = .ok a t ∧ b = f a := by
  rw [← bind_pure_comp, bind_def, M.bind] at e
  cases c : m h with
  | ok a u =>
    rw [c] at e
    have e : (Out.ok (f a) (u ++ []) : Out Q C Built β) = .ok b t := e
    injection e with e1 e2
    rw [List.append_nil] at e2
    subst e2
    exact ⟨a, rfl, e1.symm⟩
  | _ => rw [c] at e; cases e

end PhoenixToFeedProof
