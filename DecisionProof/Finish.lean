import DecisionProof.Round

/-!
# `finish`

The parsed `finish` returns `Visibility.finish`. Its two `debug_assert!`s hold, because the defaults that
were admitted are nodes that failed.
-/
namespace DecisionProof
open TimelineProof (Val Env assoc unit plainCtor)
open Visibility (Hydrators Truth Folded Evaluation Verdict hasMustHave)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### Reading an `Evaluation` -/

def readVerdict : Val → Option Verdict
  | .struct "Verdict::Shown" [("label_interstitial", .ctor "None" []), ("media", .ctor "None" []),
      ("engagement", .ctor "None" [])] => some (.Shown none none none)
  | .struct "Verdict::Shown" [("label_interstitial", .ctor "None" []), ("media", .ctor "Some" [v]),
      ("engagement", .ctor "None" [])] => (readDecided readBlur v).map fun m => .Shown none (some m) none
  | v => readWithheld v
def readEvaluation : Val → Option Evaluation
  | .struct "Evaluation::Complete" [("verdict", v), ("fail_open_defaults", .ctor "Hydrators" [.nat d])] =>
    (readVerdict v).map (.Complete · (.ofNat 64 d))
  | .struct "Evaluation::Partial" [("verdict", v), ("fail_open_defaults", .ctor "Hydrators" [.nat d])] =>
    (readVerdict v).map (.Partial · (.ofNat 64 d))
  | _ => none

abbrev shownVal (media : Option Val) : Val := .struct "Verdict::Shown"
  [("label_interstitial", .ctor "None" []), ("media", optVal media), ("engagement", .ctor "None" [])]

/-- The form of a terminal verdict. -/
theorem withheldV {v : Val} {x : Verdict} (h : readWithheld v = some x) :
    ∃ r i nm d, v = .ctor "Verdict::Withheld" [decidedVal (.ctor "Withholding::Drop" [r]) i nm] ∧ x = .Withheld d := by
  unfold readWithheld at h
  split at h
  · next v =>
    obtain ⟨d, h, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold readDecided at h
    split at h
    · next v i nm =>
      split at h
      · next a i' hv hi =>
        unfold readWithholding at hv
        split at hv
        · next r =>
          unfold plainCtor at hi
          split at hi
          · exact ⟨_, _, _, _, rfl, rfl⟩
          · cases hi
        · cases hv
      · cases h
    · cases h
  · cases h

theorem sub_mustHave {a b : Hydrators} (h : Visibility.Sub a b) (k : hasMustHave b = false) : hasMustHave a = false := by
  simp only [hasMustHave, bne_eq_false_iff_eq] at *
  rw [BitVec.and_comm] at k ⊢
  exact Visibility.and_sub_zero h k
theorem relied_sub {s : Folded} {f : Hydrators} (B : s.Bounded f) (v : Verdict) : Visibility.Sub (s.reliedOn v) f := by
  unfold Folded.reliedOn
  split
  · exact B.1
  · exact B.1
  · exact B.1.or B.2.1
  · exact (B.1.or B.2.1).or B.2.2

section
variable (W : World) (n : Nat)
@[runs] theorem run_withholdingKind (v : Val) : call W (n+1) "Withholding::kind" [.ctor "Withholding::Drop" [v]] =
    .ok (.ctor "ActionKind::Drop" []) [] := by rw [call_eq _ rfl]; simp only [de, Src.withholdingKind]
@[runs] theorem run_shown (media : Option Val) (w m e : Hydrators) :
    call W (n+1) "Decision::finish" [decisionVal media w m e] = .ok (shownVal media) [] := by
  rw [call_eq _ rfl]; simp only [de, Src.decisionFinish]
abbrev defaultsVal (w m e : Hydrators) : Val :=
  .struct "Defaults" [("withholding", hyd w), ("media", hyd m), ("engagement", hyd e)]
@[runs] theorem run_relied_shown (media : Option Val) (w m e : Hydrators) :
    call W (n+2) "Defaults::relied_on_by" [defaultsVal w m e, shownVal media] = .ok (hyd (w ||| m ||| e)) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.reliedOnBy]
@[runs] theorem run_relied_withheld (r : Val) (i nm : String) (w m e : Hydrators) :
    call W (n+2) "Defaults::relied_on_by" [defaultsVal w m e,
      .ctor "Verdict::Withheld" [decidedVal (.ctor "Withholding::Drop" [r]) i nm]] = .ok (hyd w) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.reliedOnBy]

theorem ofNat_word (h : Hydrators) : BitVec.ofNat 64 h.toNat = h := by simp

set_option maxHeartbeats 2000000 in
/-- `finish` on a state that reads as `s`, whose defaults all failed. -/
theorem run_finish {s : Folded} {media term : Option Val} (V : StateV s media term) {f : Hydrators}
    (B : s.Bounded f) :
    ∃ out, call W (n+4) "finish" [stateVal s media term, hyd f] = .ok out [] ∧
      readEvaluation out = some (Visibility.finish s f) := by
  have R := relied_sub B s.verdict
  have none_ : f = 0 → s.reliedOn s.verdict = 0 := fun e => (e ▸ R).zero
  have must : hasMustHave f = false → hasMustHave (s.reliedOn s.verdict) = false := sub_mustHave R
  have base : ∀ v, readVerdict v = some s.verdict → ∀ out,
      out = (if hasMustHave f then Val.struct "Evaluation::Partial" [("verdict", v), ("fail_open_defaults", hyd (s.reliedOn s.verdict))]
        else .struct "Evaluation::Complete" [("verdict", v), ("fail_open_defaults", hyd (s.reliedOn s.verdict))]) →
      readEvaluation out = some (Visibility.finish s f) := by
    rintro v h _ rfl
    unfold Visibility.finish
    cases hasMustHave f <;> simp only [Bool.false_eq_true, ite_true, ite_false, readEvaluation, h, Option.map_some, ofNat_word]
  cases term with
  | none =>
    have t0 : s.terminal = none := by have := V.term; simpa using this.symm
    have v0 : s.verdict = .Shown none s.media none := by simp [Folded.verdict, t0, V.label, V.engagement]
    have rel : s.reliedOn s.verdict = s.onWithholding ||| s.onMedia ||| s.onEngagement := by rw [v0]; rfl
    have rd : readVerdict (shownVal media) = some s.verdict := by
      have m := V.media
      rw [v0]
      cases media with
      | none => simp only [Option.map_none] at m; rw [Option.map_eq_none_iff.1 m.symm]; rfl
      | some x =>
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 m.symm
        rw [hy]
        show (readDecided readBlur x).map (fun m => Verdict.Shown none (some m) none) = _
        rw [← e]; rfl
    refine ⟨_, ?_, base _ rd _ rfl⟩
    rw [rel] at none_ must ⊢
    rw [call_eq _ rfl]
    by_cases z : f = 0
    · subst z
      have mz : hasMustHave 0 = false := by decide +kernel
      simp only [de, runs, Src.finish, mz, none_ rfl, decide_true]
    · cases mh : hasMustHave f
      · simp only [de, runs, Src.finish, mh, must mh, z, decide_false]
      · simp only [de, runs, Src.finish, mh, z, decide_false]
  | some t =>
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 V.term.symm
    obtain ⟨r, i, nm, d, rfl, rfl⟩ := withheldV e.symm
    have v0 : s.verdict = .Withheld d := by simp [Folded.verdict, hx]
    have rel : s.reliedOn s.verdict = s.onWithholding := by rw [v0]; rfl
    have rd : readVerdict (.ctor "Verdict::Withheld" [decidedVal (.ctor "Withholding::Drop" [r]) i nm]) =
        some s.verdict := by rw [v0]; exact e.symm
    refine ⟨_, ?_, base _ rd _ rfl⟩
    rw [rel] at none_ must ⊢
    rw [call_eq _ rfl]
    by_cases z : f = 0
    · subst z
      have mz : hasMustHave 0 = false := by decide +kernel
      simp only [de, runs, Src.finish, mz, none_ rfl, decide_true]
    · cases mh : hasMustHave f
      · simp only [de, runs, Src.finish, mh, must mh, z, decide_false]
      · simp only [de, runs, Src.finish, mh, z, decide_false]
end
end DecisionProof
