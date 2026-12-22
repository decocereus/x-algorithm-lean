import StageProof.Semantics

/-! Computations of `StageProof.M` form a lawful monad, and a recorded call moves out of a sequence. -/
namespace StageProof
variable {Q C K α β γ : Type}

theorem after_after (t u : Trace Q C K) (o : Out Q C K α) : (o.after u).after t = o.after (t ++ u) := by
  cases o <;> simp [Out.after]

@[simp] theorem after_ok (t u : Trace Q C K) (a : α) : (Out.ok a u).after t = .ok a (t ++ u) := rfl

@[simp] theorem after_nil (o : Out Q C K α) : o.after [] = o := by cases o <;> simp [Out.after]

theorem bind_def (m : M Q C K α) (f : α → M Q C K β) : (m >>= f) = m.bind f := rfl
theorem pure_def (a : α) : (pure a : M Q C K α) = fun _ => .ok a [] := rfl

theorem M.assoc (m : M Q C K α) (f : α → M Q C K β) (g : β → M Q C K γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext h
  simp only [bind_def, M.bind]
  cases m h with
  | ok a t =>
    simp only
    cases f a (h ++ t) with
    | ok b u => simp [after_after, List.append_assoc]
    | _ => rfl
  | _ => rfl

instance : LawfulMonad (M Q C K) := LawfulMonad.mk'
  (id_map := fun m => by
    funext h
    show M.bind m (fun a => pure (id a)) h = m h
    simp only [M.bind]
    cases m h <;> simp [pure_def, Out.after])
  (pure_bind := fun a f => by
    funext h
    show (f a (h ++ [])).after [] = f a h
    simp)
  (bind_assoc := M.assoc)
  (bind_pure_comp := fun _ _ => rfl)
  (bind_map := fun _ _ => rfl)

@[simp] theorem stuck_bind (f : α → M Q C K β) : (stuck >>= f) = stuck := rfl
@[simp] theorem panic_bind (f : α → M Q C K β) : (panic >>= f) = panic := rfl

theorem call_bind (e : Event Q C K) (m : M Q C K α) (f : α → M Q C K β) :
    call e (m >>= f) = call e m >>= f := by
  funext h
  simp only [call, bind_def, M.bind]
  cases m (h ++ [e]) with
  | ok a t => simp [after_after]
  | _ => rfl

theorem call_map (e : Event Q C K) (m : M Q C K α) (f : α → β) :
    call e (f <$> m) = f <$> call e m := by
  simp only [← bind_pure_comp, call_bind]

/-! Running a sequence whose first step came back. -/

theorem run_bind {m : M Q C K α} {f : α → M Q C K β} {h t u : Trace Q C K} {a : α} {b : β}
    (x : m h = .ok a t) (y : f a (h ++ t) = .ok b u) : (m >>= f) h = .ok b (t ++ u) := by
  rw [bind_def, M.bind, x]
  simp only [y, after_ok]

theorem run_map {m : M Q C K α} (f : α → β) {h t : Trace Q C K} {a : α} (x : m h = .ok a t) :
    (f <$> m) h = .ok (f a) t := by
  rw [← bind_pure_comp]
  simpa using run_bind (f := fun a => pure (f a)) x (rfl : _ = Out.ok (f a) [])

theorem run_call (e : Event Q C K) {m : M Q C K α} {h t : Trace Q C K} {a : α} (x : m (h ++ [e]) = .ok a t) :
    call e m h = .ok a (e :: t) := by
  rw [call, x]
  rfl

/-- Two sequences agree if their first steps do and the rest agrees for every value. -/
theorem step_congr {m m' : M Q C K α} {f g : α → M Q C K β} (h : m = m') (k : ∀ a, f a = g a) :
    m >>= f = m' >>= g := by
  subst h
  exact bind_congr k

end StageProof
