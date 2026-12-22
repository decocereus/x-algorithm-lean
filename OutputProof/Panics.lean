import OutputProof.Whole

/-! When `make_urt_timeline` panics. With overflow checks, `Outside.Works` is exactly what it needs. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64 enc)
open ForYou

variable {X : Type}
namespace Outside
variable (O : Outside X)

theorem fits_iff (i : Int) : fits i = true ↔ -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 := by simp [fits]
theorem unfit {i : Int} (h : ¬ (-(2 ^ 63) ≤ i ∧ i < 2 ^ 63)) : fits i = false := by
  cases e : fits i with
  | true => exact absurd ((fits_iff i).1 e) h
  | false => rfl

/-- What `build_cursor_entry` gives for a cursor of `build_cursors`, whether it can be encoded or not. -/
def entryOf (name : String) (sort : Int) (c : Entry.Cursor) (t : V X) : Ans X := run (O.file [] []) Src.buildCursorEntry [.str name, .int sort, t, enc c]

theorem entryOf_cases (name : String) (sort : Int) (c : Entry.Cursor) (t : V X) :
    (O.entryOf name sort c t = .panic ∧ O.cursorText (cursorV c) = none) ∨
    (∃ v, O.entryOf name sort c t = .ok v) ∧ (O.cursorText (cursorV c)).isSome := by
  cases h : O.cursorText (cursorV c) with
  | none => exact .inl ⟨O.cursor_panics name sort c h t, rfl⟩
  | some s =>
    obtain ⟨v, e, -⟩ := O.cursor_makes name sort c s h t
    exact .inr ⟨⟨_, e⟩, rfl⟩

macro "cursorSteps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  goes [cursors_call, cursors_const, cursors_checks, plus_nat, minus_nat, optV_none, optV_some, entryV, signedOption, number, Int.natCast_zero, $ls,*])

/-- `build_cursors` panics if a number does not fit or a cursor cannot be encoded. -/
theorem cursors_panic (checks : O.checks = true) (vs : List (V X)) (init : Int) (ends : Ends init vs) (top bottom : Option Int)
    (bad : ¬ (Room init vs.length ∧ (O.cursorText (cursorV (topOf init top))).isSome ∧ (O.cursorText (cursorV (bottomOf init vs.length bottom))).isSome)) :
    run O.cursorsFile Src.buildCursors [.list vs, .int init, optV .int top, optV .int bottom] = .panic := by
  have back : init - vs.length + 1 - (1 : Nat) = init - vs.length := by omega
  have e : O.entryOf "cursor-top" (init + 1) (topOf init top) (.tag "CursorType::TOP") =
    run (O.file [] []) Src.buildCursorEntry [.str "cursor-top", .int (init + (1 : Nat)), .tag "CursorType::TOP", .struct "UrtOrderedCursor"
      [("initial_sort_index", .int (init + (1 : Nat) + (10000 : Nat))), ("id", .some (.int (top.getD 0))),
       ("cursor_type", .some (.tag "CursorType::TOP")), ("gap_boundary_id", .none)]] := rfl
  have g : O.entryOf "cursor-bottom" (init - vs.length) (bottomOf init vs.length bottom) (.tag "CursorType::BOTTOM") =
    run (O.file [] []) Src.buildCursorEntry [.str "cursor-bottom", .int (init - vs.length), .tag "CursorType::BOTTOM", .struct "UrtOrderedCursor"
      [("initial_sort_index", .int (init - vs.length - (2 : Nat))), ("id", .some (.int (bottom.getD 0))),
       ("cursor_type", .some (.tag "CursorType::BOTTOM")), ("gap_boundary_id", .none)]] := rfl
  have h1 := O.entryOf_cases "cursor-top" (init + 1) (topOf init top) (.tag "CursorType::TOP")
  have h2 := O.entryOf_cases "cursor-bottom" (init - vs.length) (bottomOf init vs.length bottom) (.tag "CursorType::BOTTOM")
  rw [e] at h1
  rw [g] at h2
  clear e g
  unfold Src.buildCursors
  by_cases f1 : fits (init + (1 : Nat)) = true
  · by_cases f4 : fits (init - vs.length) = true ∨ vs = []
    · by_cases f2 : fits (init + (1 : Nat) + (10000 : Nat)) = true
      · rcases h1 with ⟨h1, -⟩ | ⟨⟨c, h1⟩, t1⟩
        · rcases ends with rfl | ⟨i, x, j, y, first, last⟩
          · cases top <;> simp only [Option.getD_none, Option.getD_some] at h1 <;>
              cursorSteps [i64_fits, f1, f2, h1, List.head?_nil, List.getLast?_nil] <;> rfl
          · have f4 := f4.resolve_right (by rintro rfl; cases first)
            cases top <;> simp only [Option.getD_none, Option.getD_some] at h1 <;>
              cursorSteps [i64_fits, f1, f2, f4, back, h1, first, last] <;> rfl
        · by_cases f3 : fits (init - vs.length - (2 : Nat)) = true
          · rcases h2 with ⟨h2, -⟩ | ⟨-, t2⟩
            · rcases ends with rfl | ⟨i, x, j, y, first, last⟩
              · simp only [List.length_nil, Int.ofNat_zero, Int.sub_zero] at f3 h2
                cases top <;> cases bottom <;> simp only [Option.getD_none, Option.getD_some] at h1 h2 <;>
                  cursorSteps [i64_fits, f1, f2, f3, h1, h2, List.head?_nil, List.getLast?_nil] <;> rfl
              · have f4 := f4.resolve_right (by rintro rfl; cases first)
                cases top <;> cases bottom <;> simp only [Option.getD_none, Option.getD_some] at h1 h2 <;>
                  cursorSteps [i64_fits, f1, f2, f3, f4, back, h1, h2, first, last] <;> rfl
            · refine absurd ⟨?_, t1, t2⟩ bad
              have a := (fits_iff _).1 f2
              have b := (fits_iff _).1 f3
              constructor <;> omega
          · have f3 := Bool.eq_false_iff.2 f3
            rcases ends with rfl | ⟨i, x, j, y, first, last⟩
            · simp only [List.length_nil, Int.ofNat_zero, Int.sub_zero] at f3
              cases top <;> simp only [Option.getD_none, Option.getD_some] at h1 <;>
                cursorSteps [i64_fits, i64_checked, checks, f1, f2, f3, h1, List.head?_nil, List.getLast?_nil] <;> rfl
            · have f4 := f4.resolve_right (by rintro rfl; cases first)
              cases top <;> simp only [Option.getD_none, Option.getD_some] at h1 <;>
                cursorSteps [i64_fits, i64_checked, checks, f1, f2, f3, f4, back, h1, first, last] <;> rfl
      · have f2 := Bool.eq_false_iff.2 f2
        rcases ends with rfl | ⟨i, x, j, y, first, last⟩
        · cursorSteps [i64_fits, i64_checked, checks, f1, f2, List.head?_nil, List.getLast?_nil]; rfl
        · have f4 := f4.resolve_right (by rintro rfl; cases first)
          cursorSteps [i64_fits, i64_checked, checks, f1, f2, f4, back, first, last]; rfl
    · have some_ : vs ≠ [] := fun h => f4 (.inr h)
      have f4 := Bool.eq_false_iff.2 fun h => f4 (.inl h)
      obtain ⟨i, x, j, y, first, last⟩ := ends.resolve_left some_
      cursorSteps [i64_fits, i64_checked, checks, f1, f4, back, first, last]; rfl
  · have f1 := Bool.eq_false_iff.2 f1
    rcases ends with rfl | ⟨i, x, j, y, first, last⟩
    · cursorSteps [i64_checked, f1, checks, List.head?_nil]; rfl
    · cursorSteps [i64_checked, f1, checks, first]; rfl

variable (deep : Rs → Env X → Res X (V X)) (r : Asked) (items : List (Placed X))

theorem i64_sub (init : Int) (k : Nat) (checks : O.checks = true) (h : fits (init - k) = false) :
    OutputProof.i64 (X := X) O.timelineFile.checks (init - k) = .panic := by
  rw [timeline_checks, checks]; exact i64_checked _ h

theorem sort_round_panics (checks : O.checks = true) (w : Row X) (init : Int) (env : Env X) (h : lookup "initial_sort_index" env = .some (.int init)) (k : Nat)
    (short : k < 2 ^ 63) (f : fits (init - k) = false) : eval O.timelineFile deep sortBody (("entry", w.v) :: ("i", .nat k) :: env) = .panic := by
  simp only [sortBody, sortText, timelineBody, Src.makeUrtTimeline, front, back]
  goes [Row.v, entryV, h, wrap_small k short, minus_int, O.i64_sub init k checks f]
  rfl

theorem sorts_panic (checks : O.checks = true) (rows : List (Row X)) (init : Int) (env : Env X) (h : lookup "initial_sort_index" env = .some (.int init)) :
    ∀ k : Nat, k + rows.length < 2 ^ 63 → (∃ j : Nat, k ≤ j ∧ j < k + rows.length ∧ fits (init - j) = false) →
    rounds "i" "entry" (eval O.timelineFile deep sortBody) k (rows.map Row.v) env = .panic := by
  induction rows with
  | nil => rintro k - ⟨j, a, b, -⟩; simp only [List.length_nil] at b; omega
  | cons w ws ih =>
    rintro k short ⟨j, a, b, c⟩
    rw [List.length_cons] at short b
    simp only [List.map_cons, rounds]
    cases f : fits (init - k) with
    | false => rw [O.sort_round_panics deep checks w init env h k (by omega) f]; rfl
    | true =>
      have next : k ≠ j := by rintro rfl; rw [f] at c; cases c
      have step := ih (k + 1) (by omega) ⟨j, by omega, by omega, c⟩
      simp only [O.sort_round deep w init env h k (by omega) f, ok_bind, leave,
        List.length_cons, show env.length + 1 + 1 - (env.length + 2) = 0 by omega, show env.length + 1 + 1 - env.length = 2 by omega, List.drop_zero,
        List.drop_succ_cons, lookup, ite_true, orStuck_some, step, panic_bind]

theorem finish_panics (wide : ∀ x ∈ items, x.kind.Wide) (vs acts ins : List (V X)) (last : Option String)
    (cursors : run O.cursorsFile Src.buildCursors [.list vs, .int (Entry.initialSortIndex O.now r.cursor),
      optV .int (Entry.postIds (items.map fun x => O.item x.kind)).head?, optV .int (Entry.postIds (items.map fun x => O.item x.kind)).getLast?] = .panic) :
    seq O.timelineFile deep (back 8 timelineBody) (("entries", .list vs) :: O.readEnv r items acts ins last) = .panic := by
  simp only [timelineBody, Src.makeUrtTimeline, back]
  goes [readEnv, Asked.env, timeline_call, timelineFns, O.ids_run items wide, cursors]

theorem run_panics (h : seq O.timelineFile (evalN O.timelineFile 2) timelineBody (r.env items) = .panic) :
    run O.timelineFile Src.makeUrtTimeline (r.args items) = .panic := by
  have text : ∃ m t, Src.makeUrtTimeline = .fn m timelineParams t (.blk timelineBody) := ⟨_, _, rfl⟩
  obtain ⟨_, _, text⟩ := text
  rw [text, run_fn, params_run]
  simp only [show evalN O.timelineFile 3 = eval O.timelineFile (evalN O.timelineFile 2) from rfl, eval, h]
  rfl

/-- **When the program has overflow checks it panics whenever `Works` fails**: a sort index or the number inside a cursor does
not fit into an `i64`, or a cursor cannot be encoded. -/
theorem timeline_panics (checks : O.checks = true) (wide : ∀ x ∈ items, x.kind.Wide) (short : items.length < 2 ^ 63) (bad : ¬ O.Works r items) :
    run O.timelineFile Src.makeUrtTimeline (r.args items) = .panic := by
  apply run_panics
  obtain ⟨rows, acts, new, last, ran, s, -⟩ := O.loop_run (evalN O.timelineFile 2) r items wide ((O.orders r items).map Order.v)
  have bad' := fun a b c => bad ⟨wide, short, a, b, c⟩
  generalize e : Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce none (items.map fun x => O.item x.kind) = es at *
  have long : rows.length = es.length := by simpa using congrArg List.length s
  have few : es.length < 2 ^ 63 := by
    have := renderAll_short (Entry.initialSortIndex O.now r.cursor) r.nonce (items.map fun x => O.item x.kind) none
    rw [e, List.length_map] at this
    omega
  rw [seq_split _ _ 6 _ _ (by decide) (by decide) (by decide), O.start, ok_bind, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide),
    show front 1 (back 6 timelineBody) = loopText from rfl, ran, ok_bind, show back 1 (back 6 timelineBody) = back 7 timelineBody from rfl,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), show front 1 (back 7 timelineBody) = sortText from rfl]
  by_cases all : ∀ j, j < rows.length → fits (Entry.initialSortIndex O.now r.cursor - (j : Nat)) = true
  · rw [O.sort_run (evalN O.timelineFile 2) r items rows acts _ last (by omega) all, ok_bind]
    have size : ((placeRows (Entry.initialSortIndex O.now r.cursor) rows).map Row.v).length = es.length := by rw [List.length_map, placeRows_length, long]
    exact O.finish_panics _ r items wide _ acts _ last (O.cursors_panic checks _ _ (ends rows _) _ _ (by
      rw [size]; rintro ⟨a, b, c⟩; exact bad' a b c))
  · have ⟨j, h⟩ := Classical.not_forall.1 all
    have ⟨a, b⟩ := Classical.not_imp.1 h
    have := O.sorts_panic (evalN O.timelineFile 2) checks rows (Entry.initialSortIndex O.now r.cursor)
      (("entries", .list (rows.map Row.v)) :: O.readEnv r items acts ((O.orders r items).map Order.v ++ new.map coverV) last) rfl 0 (by omega)
      ⟨j, by omega, by omega, Bool.eq_false_iff.2 b⟩
    rw [sort_text]
    generalize sortBody = body at this
    generalize evalN O.timelineFile 2 = deep at this ⊢
    goes [this]

end Outside
end OutputProof
