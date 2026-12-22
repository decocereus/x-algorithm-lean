import HydrationProof.Update

/-! `run`, `fetch_output` and `apply_output` of a hydrator, run from source. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

hyd_eqns futOf
attribute [hyd] nameM cands

theorem lt_of_get {s : St Q C} {a : Nat} {v : Val Q C} (h : s.cells[a]? = some v) : a < s.cells.length :=
  (List.getElem?_eq_some_iff.mp h).1

@[hyd] theorem rd_answers (s : St Q C) (rs : List (Answer C)) : rd s (answers rs) = some (answers rs) := rfl

namespace Hyd
variable (h : Hyd Q C)

@[hyd] theorem own_name : h.own.meth "self" "name" = some fun _ => nameM := rfl
@[hyd] theorem own_checked : h.own.checkedLen = some (callFn {} Src.checkedLen) := rfl
theorem own_update : h.own.meth "self" "update" = some fun _ => updateM h.update := rfl

theorem hydrate_for_stage_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn h.own Src.hydrateForStage [.obj "self" i, .qry q, cands cs, stage t] s =
      .ok (futOf ((h.hydrate q cs).map answers)) s := by
  cases e : h.hydrate q cs <;>
    simp [hyd, Src.hydrateForStage, own, e, readM, uncands_map]

theorem run_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn h.runs Src.run [.obj "self" i, .qry q, cands cs, stage t] s =
      .ok (futOf ((h.hydrate q cs).map fun rs => answers (checked rs cs.length))) s := by
  have H := hydrate_for_stage_run h i q cs
  simp only [cands] at H
  cases e : h.hydrate q cs <;> rw [e] at H <;>
    simp [hyd, Src.run, runs, Ctx.add, H, checked_len_run]

/-- **`fetch_output`** boxes a list with one answer for each candidate, whatever `hydrate` returned. -/
theorem fetch_output_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn h.full Src.fetchOutput [.obj "self" i, .qry q, cands cs, stage t] s = .ok (futOf (h.out q cs)) s := by
  have H := run_run h i q cs
  simp only [cands] at H
  cases e : h.hydrate q cs <;> rw [e] at H <;>
    simp [hyd, Src.fetchOutput, full, Ctx.add, H, out, output, e]

/-- **`apply_output`** on a boxed list of answers of any length. -/
theorem apply_answers (i a : Nat) (q : Q) (cs : List C) (rs : List (Answer C)) (s : St Q C)
    (hs : s.cells[a]? = some (cands cs)) :
    callFn h.full Src.applyOutput [.obj "self" i, .qry q, .ref a none, output (.box answersTy (answers rs))] s =
      .ok .unit (s.put a (settle h.update cs rs)) := by
  have H := fun s => update_all_run h.own h.update h.own_update i 0 cs rs (s := s)
  simp only [cands] at H hs
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hs
  simp [hyd, Src.applyOutput, full, Ctx.add, output, h1, h2, H, answersTy, Src.run, St.put]

/-- **`apply_output`** on a box of any other type does nothing. -/
theorem apply_other (i a : Nat) (q : Q) (cs : List C) (t : Rs) (v : Val Q C) (s : St Q C)
    (hs : s.cells[a]? = some (cands cs)) (ht : t ≠ answersTy) :
    callFn h.full Src.applyOutput [.obj "self" i, .qry q, .ref a none, output (.box t v)] s = .ok .unit s := by
  simp only [cands] at hs
  simp [answersTy, hyd, Src.run] at ht
  simp [hyd, Src.applyOutput, full, Ctx.add, output, ht, lt_of_get hs]

theorem unanswer_map (rs : List (Answer C)) : (rs.map (encA (Q := Q))).filterMap comp.unanswer = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [encA, comp.unanswer, ih]

/-- The pipeline's calls of a hydrator that keeps the defaults, run from source, do what `comp` says. -/
theorem comp_apply (i a : Nat) (q : Q) (cs₀ cs : List C) (o : Val Q C) (s : St Q C)
    (ho : h.comp.fetch q cs₀ = some o) (hs : s.cells[a]? = some (cands cs)) :
    callFn h.full Src.applyOutput [.obj "self" i, .qry q, .ref a none, o] s =
      .ok .unit (s.put a (h.comp.apply q cs o)) := by
  simp only [comp, out, Option.map_eq_some_iff] at ho
  obtain ⟨rs, -, rfl⟩ := ho
  rw [apply_answers h i a q cs _ s hs]
  simp only [comp, output, answers, ite_true, unanswer_map]
end Hyd

namespace Two
variable (h : Two Q C)

@[hyd] theorem own_name : h.own.meth "self" "name" = some fun _ => nameM := rfl

theorem run_fetch_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn h.own Src.runFetch [.obj "self" i, .qry q, cands cs, stage t] s =
      .ok (futOf ((h.fetch q cs).map encF)) s := by
  rcases e : h.fetch q cs with _ | e | v <;>
    simp [hyd, Src.runFetch, own, e, readM, uncands_map, encF]

/-- The blanket impl's **`fetch_output`** passes the fetched value on. Nothing compares its shape with the
number of candidates. -/
theorem fetch_output_run (i : Nat) (q : Q) (cs : List C) (t : String) (s : St Q C) :
    callFn h.full Src.implFetchOutput [.obj "self" i, .qry q, cands cs, stage t] s = .ok (futOf (h.out q cs)) s := by
  have H := run_fetch_run h i q cs
  simp only [cands] at H
  cases e : h.fetch q cs <;> rw [e] at H <;>
    simp [hyd, Src.implFetchOutput, full, Ctx.add, H, out, output, e]

/-- The blanket impl's **`apply_output`** calls `apply` after a successful fetch and does nothing after a
failed one. -/
theorem apply_output_run (i a : Nat) (q : Q) (cs : List C) (r : Except String (Val Q C)) (s : St Q C)
    (hs : s.cells[a]? = some (cands cs)) :
    callFn h.full Src.implApplyOutput [.obj "self" i, .qry q, .ref a none, output (.box fetchedTy (encF r))] s =
      .ok .unit (s.put a (match r with | .ok v => h.apply q cs v | .error _ => cs)) := by
  simp only [cands] at hs
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hs
  cases r <;>
    simp [hyd, Src.implApplyOutput, full, own, Ctx.add, output, h1, h2, fetchedTy, asT, Src.runFetch, St.put, encF,
      applyM, uncands_map]

theorem comp_apply (i a : Nat) (q : Q) (cs₀ cs : List C) (o : Val Q C) (s : St Q C)
    (ho : h.comp.fetch q cs₀ = some o) (hs : s.cells[a]? = some (cands cs)) :
    callFn h.full Src.implApplyOutput [.obj "self" i, .qry q, .ref a none, o] s =
      .ok .unit (s.put a (h.comp.apply q cs o)) := by
  simp only [comp, out, Option.map_eq_some_iff] at ho
  obtain ⟨r, -, rfl⟩ := ho
  rw [apply_output_run h i a q cs r s hs]
  cases r <;> simp only [comp, output, encF, ite_true]
end Two
end HydrationProof
