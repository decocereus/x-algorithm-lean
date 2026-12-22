import OutputProof.Marshal

/-! The cursors of a timeline, from the text of `cursors.rs` and `cursor_post_ids`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64 enc)
open ForYou

variable {X : Type}

/-- For a `u64`, `wrap64` is the cast of `Entry.lean`. -/
theorem wrap_i64 (n : Nat) (h : n < 2 ^ 64) : wrap64 n = Entry.i64 n := by
  unfold wrap64 Entry.i64
  rw [Int.bmod_def]
  split <;> split <;> omega

namespace Outside
variable (O : Outside X)

/-- `initial_sort_index` -/
theorem initial_run (c : Option Entry.Cursor) :
    run (O.file [] []) Src.initialSortIndex [enc c] = .ok (.int (Entry.initialSortIndex O.now c)) := by
  cases c with
  | none => rfl
  | some c =>
    obtain ⟨s, _, t, _⟩ := c
    cases t with
    | none => rfl
    | some t => cases t <;> rfl

/-- A cursor as `cursor_to_string` gets it. -/
def cursorV (c : Entry.Cursor) : V X := .con "RequestCursor::UrtOrderedCursor" (enc c)

def cursorsFile : World X := O.file
  [("TOP_CURSOR_OFFSET", Src.topCursorOffset), ("CURSOR_TOP_ENTRY_ID", Src.cursorTopId), ("CURSOR_BOTTOM_ENTRY_ID", Src.cursorBottomId)]
  [("build_cursor_entry", Src.buildCursorEntry, O.file [] [])]

/-- `build_cursor_entry`. It panics if the cursor cannot be encoded. -/
theorem cursor_makes (name : String) (sort : Int) (c : Entry.Cursor) (text : String) (h : O.cursorText (cursorV c) = some text) (t : V X) :
    Makes (run (O.file [] []) Src.buildCursorEntry [.str name, .int sort, t, enc c]) s!"{name}-{sort}" sort { cursor := some text } := by
  unfold Src.buildCursorEntry
  have h' : O.cursorText (.con "RequestCursor::UrtOrderedCursor" (enc c)) = some text := h
  goes [call_file, const_file, checks_file, h', optV]
  exact makes_of rfl (by glue) rfl

theorem cursor_panics (name : String) (sort : Int) (c : Entry.Cursor) (h : O.cursorText (cursorV c) = none) (t : V X) :
    run (O.file [] []) Src.buildCursorEntry [.str name, .int sort, t, enc c] = .panic := by
  unfold Src.buildCursorEntry
  have h' : O.cursorText (.con "RequestCursor::UrtOrderedCursor" (enc c)) = none := h
  goes [call_file, const_file, checks_file, h', optV]
  rfl

theorem cursors_checks : O.cursorsFile.checks = O.checks := rfl
theorem cursors_const (p : String) : O.cursorsFile.const p =
    match lookup p [("TOP_CURSOR_OFFSET", (.nat 10000 : V X)), ("CURSOR_TOP_ENTRY_ID", .str "cursor-top"), ("CURSOR_BOTTOM_ENTRY_ID", .str "cursor-bottom")] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "TOP_CURSOR_OFFSET" = p
  · subst h0; rfl
  by_cases h1 : "CURSOR_TOP_ENTRY_ID" = p
  · subst h1; rfl
  by_cases h2 : "CURSOR_BOTTOM_ENTRY_ID" = p
  · subst h2; rfl
  simp only [cursorsFile, file, lookup, h0, h1, h2, ite_false]
theorem cursors_call (f : String) (as : List (V X)) : O.cursorsFile.call f as =
    match lookup f [("build_cursor_entry", Src.buildCursorEntry, O.file [] [])] with | .some (r, W) => run W r as | .none => O.reach f as := rfl

theorem fits_of {i : Int} (h : -(2 ^ 63) ≤ i ∧ i < 2 ^ 63) : fits i = true := decide_eq_true h
theorem plus_nat (c : Bool) (a : Int) (b : Nat) : plus (X := X) c (.int a) (.nat b) = i64 c (a + b) := rfl
theorem minus_nat (c : Bool) (a : Int) (b : Nat) : minus (X := X) c (.int a) (.nat b) = i64 c (a - b) := rfl
theorem i64_fits (c : Bool) (i : Int) (h : fits i = true) : OutputProof.i64 (X := X) c i = .ok (.int i) := by simp [OutputProof.i64, h]
theorem i64_checked (i : Int) (h : fits i = false) : OutputProof.i64 (X := X) true i = .panic := by simp [OutputProof.i64, h]

/-- The numbers of a timeline with `n` entries between the cursors fit into an `i64`. -/
def Room (init : Int) (n : Nat) : Prop := -(2 ^ 63) ≤ init - n - 2 ∧ init + 10001 < 2 ^ 63

/-- The first and the last of the entries between the cursors. -/
def Ends (init : Int) (vs : List (V X)) : Prop :=
  vs = [] ∨ ∃ i c j d, vs.head? = some (entryV i init c) ∧ vs.getLast? = some (entryV j (init - vs.length + 1) d)

def topOf (init : Int) (top : Option Int) : Entry.Cursor := ⟨init + 1 + 10000, some (top.getD 0), some .top, none⟩
def bottomOf (init : Int) (n : Nat) (bottom : Option Int) : Entry.Cursor := ⟨init - n - 2, some (bottom.getD 0), some .bottom, none⟩

/-- `build_cursors` -/
theorem cursors_make (vs : List (V X)) (init : Int) (ends : Ends init vs) (room : Room init vs.length) (top bottom : Option Int) (a b : String)
    (ha : O.cursorText (cursorV (topOf init top)) = some a) (hb : O.cursorText (cursorV (bottomOf init vs.length bottom)) = some b) :
    ∃ c d, run O.cursorsFile Src.buildCursors [.list vs, .int init, optV .int top, optV .int bottom] =
        .ok (.tup [entryV s!"cursor-top-{init + 1}" (init + 1) c, entryV s!"cursor-bottom-{init - vs.length}" (init - vs.length) d]) ∧
      showing c = { cursor := some a } ∧ showing d = { cursor := some b } := by
  obtain ⟨low, high⟩ := room
  obtain ⟨c, e, sc⟩ := O.cursor_makes "cursor-top" (init + 1) _ a ha (.tag "CursorType::TOP")
  obtain ⟨d, g, sd⟩ := O.cursor_makes "cursor-bottom" (init - vs.length) _ b hb (.tag "CursorType::BOTTOM")
  refine ⟨c, d, ?_, sc, sd⟩
  have e' : run (O.file [] []) Src.buildCursorEntry [.str "cursor-top", .int (init + (1 : Nat)), .tag "CursorType::TOP", .struct "UrtOrderedCursor"
      [("initial_sort_index", .int (init + (1 : Nat) + (10000 : Nat))), ("id", .some (.int (top.getD 0))),
       ("cursor_type", .some (.tag "CursorType::TOP")), ("gap_boundary_id", .none)]] = _ := e
  have g' : run (O.file [] []) Src.buildCursorEntry [.str "cursor-bottom", .int (init - vs.length), .tag "CursorType::BOTTOM", .struct "UrtOrderedCursor"
      [("initial_sort_index", .int (init - vs.length - (2 : Nat))), ("id", .some (.int (bottom.getD 0))),
       ("cursor_type", .some (.tag "CursorType::BOTTOM")), ("gap_boundary_id", .none)]] = _ := g
  have f1 : fits (init + (1 : Nat)) = true := fits_of (by omega)
  have f2 : fits (init + (1 : Nat) + (10000 : Nat)) = true := fits_of (by omega)
  have f3 : fits (init - vs.length - (2 : Nat)) = true := fits_of (by omega)
  have f4 : fits (init - vs.length) = true := fits_of (by omega)
  have t (i : Int) : s!"{"cursor-top"}-{i}" = s!"cursor-top-{i}" := by glue
  have u (i : Int) : s!"{"cursor-bottom"}-{i}" = s!"cursor-bottom-{i}" := by glue
  rw [← t, ← u]
  unfold Src.buildCursors
  rcases ends with rfl | ⟨i, x, j, y, first, last⟩
  · simp only [List.length_nil, Int.ofNat_zero, Int.sub_zero] at *
    cases top <;> cases bottom <;> simp only [Option.getD_none, Option.getD_some] at e' g' <;>
      goes [cursors_call, cursors_const, cursors_checks, plus_nat, minus_nat, i64_fits, f1, f2, f3, List.head?_nil, List.getLast?_nil, optV, signedOption,
        number, e', g', Option.getD_none, Option.getD_some, Int.ofNat_zero, Int.natCast_zero] <;> rfl
  · have back : init - vs.length + 1 - (1 : Nat) = init - vs.length := by omega
    cases top <;> cases bottom <;> simp only [Option.getD_none, Option.getD_some] at e' g' <;>
      goes [cursors_call, cursors_const, cursors_checks, plus_nat, minus_nat, i64_fits, f1, f2, f3, f4, first, last, back, optV, signedOption, entryV,
        number, e', g', Option.getD_none, Option.getD_some, Int.ofNat_zero, Int.natCast_zero] <;> rfl

end Outside
end OutputProof
