import LateSelectionProof.Carousel

/-! The parsed `VideoCarouselFilter` as a function, the switches of the late filters, and `Filter::run` around a filter. -/
namespace LateSelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open TopKProof (Request call handle unitV)
variable {F : Type}
set_option linter.unusedSimpArgs false

section
variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)} {fm : FloatModel F}
variable (a : Asks fs ps r noVideos k cell) {P : Picker F} {pick : List (Late F) → List (Late F) → List (Late F)} (h : Picks P fs k pick)
include a h

/-- **The parsed `VideoCarouselFilter::filter`**, for any posts and any carousel that `select_videos` picks. -/
theorem carousel_run (cs : List (Late F)) (s : Env F) : carouselFn fm P [.val me, .val (queryV fs), .val (encs cs)] s =
    .ok (filterV (carouselStep r k (P.excluded (queryV fs)) pick cs).1) s := by
  obtain ⟨b, hb, he⟩ := carousel_body (fm := fm) a h cs
  unfold carouselFn
  rw [hb]
  simp [rust, me, encs] at he ⊢
  rw [he]
  simp [rust, carouselEnd]

/-- **What it writes.** The empty cell of the request gets the carousel. A cell with a value keeps it. No other field changes. -/
theorem carousel_writes (cs : List (Late F)) (s : Env F) : queryAfter (carouselCtx fm P) carouselBody [.val me, .val (queryV fs), .val (encs cs)] s =
    some (queryV (stored fs cell (carouselStep r k (P.excluded (queryV fs)) pick cs).2)) := by
  obtain ⟨b, hb, he⟩ := carousel_body (fm := fm) a h cs
  rw [hb]
  simp [queryAfter, rust, me, encs] at he ⊢
  rw [show eval (carouselCtx fm P) b _ = _ from he]
  rfl
end

/-! ## The switches -/

section
variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)} (fm : FloatModel F)
variable (a : Asks fs ps r noVideos k cell) (s : Env F)
theorem always_run : alwaysFn fm [.val me, .val (queryV fs)] s = .ok (.bool true) s := by simp [alwaysFn, Src.alwaysOn, rust, me]
include a
theorem ancestorOn_run : ancestorOnFn fm [.val me, .val (queryV fs)] s = .ok (.bool noVideos) s := by
  simp [ancestorOnFn, Src.ancestorOn, rust, me, a.noVideos]
theorem carouselOn_run : carouselOnFn fm [.val me, .val (queryV fs)] s = .ok (.bool r.carousel) s := by
  simp [carouselOnFn, Src.carouselOn, rust, me, FiveProof.enabled_on a.wants]
end

/-! ## `Filter::run` -/

/-- A step ends with `v`, or panics. -/
def Or (v : Val F) (s : Env F) (x : Res F (Val F)) : Prop := x = .ok v s ∨ x = .panic

@[rust] theorem rd_filterV (fm : FloatModel F) (s : Env F) (r : List (Late F) × List (Late F)) : rd fm s (filterV r) = some (filterV r) := rfl
@[rust] theorem isRef_filterV (r : List (Late F) × List (Late F)) : isRef (filterV r) = false := rfl
@[rust] theorem kept_filterV (r : List (Late F) × List (Late F)) : fieldV "kept" (filterV r) = some (encs r.1) := rfl
@[rust] theorem removed_filterV (r : List (Late F) × List (Late F)) : fieldV "removed" (filterV r) = some (encs r.2) := rfl

theorem cast_u64 (fm : FloatModel F) (n : Nat) : castV fm "u64" (usz n) = some (.int .u64 (wrap .u64 n)) := rfl
theorem cast_f64 (fm : FloatModel F) (n : Nat) : castV fm "f64" (usz n) = some (.flt (fm.ofInt n)) := rfl

theorem add_usz (fm : FloatModel F) (a b : Nat) (s : Env F) (h : a + b < 2 ^ 64) : arithL fm "+" (usz a) (usz b) s = .ok (usz (a + b)) s := by
  have e : (mkInt .usize ((a : Int) + b) : Option (Val F)) = some (.int .usize ((a : Int) + b)) := by
    unfold mkInt; exact ite_eq_left (by simp only [IntTy.lo, IntTy.hi]; omega)
  simp [arithL, arith, usz, unify, e, orPanic]
theorem pos_usz (fm : FloatModel F) (n : Nat) (s : Env F) : arithL fm ">" (usz n) (.int .lit 0) s = .ok (.bool (decide (0 < n))) s := by
  simp [arithL, arith, usz, unify]
theorem div_flt (fm : FloatModel F) (a b : F) (s : Env F) : arithL fm "/" (.flt a) (.flt b) s = .ok (.flt (fm.div a b)) s := rfl

theorem stat_ends (P : Meters F) (fm : FloatModel F) (stage : String) (r : List (Late F) × List (Late F)) (s : Env F) :
    Or .unit s (P.stat fm [.val me, .val (filterV r), .val (ctorV stage)] s) := by
  unfold Or
  cases h1 : P.receiver [] with
  | none => right; simp [Meters.stat, Src.filterStat, rust, call, h1, me]
  | some x => cases x with
    | none => left; simp [Meters.stat, Src.filterStat, rust, call, h1, unitV, me]
    | some x =>
      cases h2 : P.name [.ctor "Self" []] with
      | none => right; simp [Meters.stat, Src.filterStat, rust, call, h1, h2, me]
      | some name =>
        simp [Meters.stat, Src.filterStat, rust, call, h1, h2, me, encs, handle, Meters.format, asStrFn]
        generalize P.labels _ = a
        cases a with
        | none => right; simp [rust]
        | some a =>
          simp [rust, cast_u64]
          generalize P.incr _ = b
          cases b with
          | none => right; simp [rust]
          | some b =>
            simp [rust, cast_u64, h2]
            generalize P.labels _ = c
            cases c with
            | none => right; simp [rust]
            | some c =>
              simp [rust, cast_u64]
              generalize P.incr _ = d
              cases d with
              | none => right; simp [rust]
              | some d => left; simp [rust, unitV]

/-- **`Filter::run` gives back what `filter` gave, or panics.** The counts, the rate and the names go to statistics and tracing. They change nothing. -/
theorem run_ends (P : Meters F) (fm : FloatModel F) (filter : List (Arg F) → Env F → Res F (Val F)) (fs : List (String × Val F)) (stage : String)
    (cs : List (Late F)) (r : List (Late F) × List (Late F)) (small : r.1.length + r.2.length < 2 ^ 64)
    (h : ∀ s, filter [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV r) s) (s : Env F) :
    Or (filterV r) s (P.run fm filter [.val me, .val (queryV fs), .val (encs cs), .val (ctorV stage)] s) := by
  simp only [me, encs] at h
  cases h1 : P.name [.ctor "Self" []] with
  | none => right; simp [Meters.run, Src.filterRun, rust, call, me, encs, h1]
  | some name =>
    simp [Meters.run, Src.filterRun, rust, call, me, encs, h1]
    generalize P.typeName _ = a
    cases a with
    | none => right; simp [rust]
    | some a =>
      simp [rust]
      generalize P.begin _ = b
      cases b with
      | none => right; simp [rust]
      | some b =>
        simp [rust, h, handle]
        generalize P.finish _ = c
        cases c with
        | none => right; simp [rust]
        | some c =>
          cases hc : P.current [] with
          | none =>
            by_cases h0 : 0 < r.1.length + r.2.length <;> right <;> simp [rust, add_usz _ _ _ _ small, pos_usz, cast_f64, div_flt, h0, hc]
          | some d =>
            have stat := stat_ends P fm stage r
            simp only [me, ctorV] at stat
            by_cases h0 : 0 < r.1.length + r.2.length <;> simp [rust, add_usz _ _ _ _ small, pos_usz, cast_f64, div_flt, h0, hc, handle]
            all_goals
              generalize P.record _ = o1
              cases o1 with
              | none => right; simp [rust]
              | some o1 =>
                simp [rust]
                generalize P.record _ = o2
                cases o2 with
                | none => right; simp [rust]
                | some o2 =>
                  simp [rust, Meters.format, asStrFn]
                  generalize P.record _ = o3
                  cases o3 with
                  | none => right; simp [rust]
                  | some o3 =>
                    simp [rust]
                    generalize hs : P.stat fm _ _ = z
                    rcases (hs ▸ stat _ : Or _ _ z) with e | e <;> subst e
                    · left; simp [rust]
                    · right; simp [rust]
end LateSelectionProof
