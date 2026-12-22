import ServerProof.Laws

/-! A parsed function is its statements, run on its parameters. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
variable {X : Type}

def bodyOf : Rs → Rs
  | .fn _ _ _ (.blk b) => b
  | _ => .nil

def paramsOf : Rs → Rs
  | .fn _ ps _ _ => ps
  | _ => .nil

/-- A function is its body, run on its parameters. -/
theorem run_body {E : Type} (G : World X E) (f : Rs) (as : List (V X)) (env : Env X) (text : ∃ m r, f = .fn m (paramsOf f) r (.blk (bodyOf f)))
    (ps : params (paramsOf f) as = .some env) (no : mutParams (paramsOf f) = []) :
    run G f as = catching (seq G (evalN G 1) (bodyOf f) env) >>= fun r => pure (r.1, []) := by
  obtain ⟨m, r, text⟩ := text
  generalize paramsOf f = P at *
  generalize bodyOf f = B at *
  subst text
  simp only [run, ps, no, show evalN G 2 = eval G (evalN G 1) from rfl, eval, List.mapM_nil]
  funext h
  simp only [bind_def, M.bind, catching]
  cases seq G (evalN G 1) B env h <;> simp [pure_def, orStuck, Out.after]


theorem back_back (k a : Nat) (s : Rs) : back k (back a s) = back (a + k) s := by
  induction a generalizing s with
  | zero => simp [back]
  | succ a ih =>
    rw [Nat.succ_add]
    cases s with
    | cons x r => exact ih r
    | _ => cases k <;> rfl

end HandlerProof
