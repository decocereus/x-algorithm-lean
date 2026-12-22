import GuardProof.Encode

/-! # Running the program by rewriting -/
namespace GuardProof

theorem call_eq {f r} (n : Nat) (vs : List Val) (h : assoc f functions = some r) :
    (G (n + 1)).call f vs = runFn (G n) r vs := by
  show (match assoc f functions with | some r => runFn (G n) r vs | none => library f vs) = _
  rw [h]
theorem out_eq {f r} (n : Nat) (vs : List Val) (h : assoc f functions = some r) :
    (G (n + 1)).out f vs = runOut (G n) r vs := by
  show ((assoc f functions).bind fun r => runOut (G n) r vs) = _
  rw [h]; rfl
theorem binop_eq (a b : Val) : binop "==" a b = (equal a b).map .bool := rfl
theorem binop_ne (a b : Val) : binop "!=" a b = (equal a b).map (.bool !·) := rfl
theorem outNames_eq (s : String) : outNames.contains s = decide (s = "leaves") := by simp [outNames]
/-- Unfolds the evaluator on a given tree. Calls and constants of the program stay. -/
macro "rust" : tactic => `(tactic| simp only [gd, val, pure, runFn, closMeth, lib, Match.seq, outNames_eq,
  Bridge.namesOf, Bridge.hasMutRef, Bridge.patVars, Bool.false_eq_true, ite_false, ite_true, List.isEmpty_nil,
  List.append_nil, List.nil_append, List.cons_append, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
  Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.map_map, Option.map_id_fun', Function.comp_def,
  Bool.not_true, Bool.not_false, Bool.or_self, String.reduceEq, reduceIte, decide_false, decide_true,
  or_true, true_or, or_self, String.reduceAppend, id_eq, Nat.sub_self, List.drop_zero, List.drop_succ_cons, Nat.reduceSub, Nat.reduceAdd])
theorem foldOf_enc {α β} (F : Val → Val → Option Val) (e : α → Val) (d : β → Val) (op : α → β → α)
    (l : List β) (h : ∀ a, ∀ b ∈ l, F (e a) (d b) = some (e (op a b))) (a : α) :
    foldOf F (e a) (l.map d) = some (e (l.foldl op a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, foldOf, h a b (List.mem_cons_self ..), Option.bind_some, List.foldl_cons]
    exact ih (fun a c m => h a c (List.mem_cons_of_mem _ m)) _



end GuardProof
