import Bridge.Syntax

/-!
# Which fields of a candidate may a function write?

The published `apply`, `update` and `merge` functions change candidates through `candidate.f = e` only.
This module gives every Rust text a set of possible effects on the candidates, and a check that reads off the
fields that may change.

`Runs` relates a candidate before and after a statement. It says what *may* happen, so it is wider than the
Rust: a value that is assigned can be anything, both branches of an `if` are possible, and control may leave
at any point, which covers `continue`, `return` and a panic. For any form the definition does not cover, every
change is possible (`Runs.other`). A gap in it can therefore not hide a write.

A form is covered if it writes a field of the candidate, or is built from covered forms, or cannot write to
the candidate because it does not mention it. A comparison `candidate.f == e` may read a field.

This is a definition. It is not proved to match rustc.
-/
namespace HydrationProof.Fields
open Bridge (Rs)

/-- A candidate, as its fields. -/
abbrev Rec (V : Type) := String → V

def isRead : Rs → Bool
  | .field (.var _) _ => true
  | _ => false

/-- The names `ban` do not occur, except where a field is an operand of a binary operator. -/
def quiet (ban : List String) : Rs → Bool
  | .var x | .bindMut x => !ban.contains x
  | .bin _ a b => (isRead a || quiet ban a) && (isRead b || quiet ban b)
  | .nil | .int .. | .flt .. | .str _ | .bool _ | .path _ | .brk | .cont | .wild | .ty .. => true
  | .cons a b | .and a b | .or a b | .index a b | .call a b | .clos a b | .letc a b | .mtch a b | .assign a b
  | .opAssign _ a b | .struct _ a b | .range a b | .rep a b | .alt a b | .param a b | .const _ a b
  | .feature _ a b => quiet ban a && quiet ban b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .cast a _ | .tryE a | .blk a | .semi a
  | .ret a | .init _ a | .tup a | .arr a | .structDecl _ a => quiet ban a
  | .mcall a _ _ b => quiet ban a && quiet ban b
  | .ite a b c | .arm a b c | .forE a b c => quiet ban a && quiet ban b && quiet ban c
  | .letS a _ b c => quiet ban a && quiet ban b && quiet ban c
  | .fn .. => false

/-- The form at the top of a statement is covered. `c` is the candidate. -/
def known (ban : List String) (c : String) : Rs → Bool
  | .assign (.field (.var x) _) e => x == c && quiet ban e
  | .nil | .cons .. | .blk _ | .semi _ => true
  | .ite b _ _ => quiet ban b
  | .letS p _ e _ => quiet ban p && quiet ban e
  | e => quiet ban e

variable {V : Type}

inductive Runs (ban : List String) (c : String) : Rs → Rec V → Rec V → Prop
  /-- Nothing is written, or control leaves. -/
  | stop (e r) : Runs ban c e r r
  | set (f e r v) : Runs ban c (.assign (.field (.var c) f) e) r (fun x => if x = f then v else r x)
  | seq {h t r r₁ r₂} : Runs ban c h r r₁ → Runs ban c t r₁ r₂ → Runs ban c (.cons h t) r r₂
  | blk {ss r r'} : Runs ban c ss r r' → Runs ban c (.blk ss) r r'
  | semi {e r r'} : Runs ban c e r r' → Runs ban c (.semi e) r r'
  | then_ {b t e r r'} : Runs ban c t r r' → Runs ban c (.ite b t e) r r'
  | else_ {b t e r r'} : Runs ban c e r r' → Runs ban c (.ite b t e) r r'
  | letElse {p ty e els r r'} : Runs ban c els r r' → Runs ban c (.letS p ty e els) r r'
  | other {e} (r r') : known ban c e = false → Runs ban c e r r'

/-- Every form that can be reached is covered. -/
def covered (ban : List String) (c : String) : Rs → Bool
  | .cons h t => covered ban c h && covered ban c t
  | .blk ss => covered ban c ss
  | .semi e => covered ban c e
  | .ite b t e => quiet ban b && covered ban c t && covered ban c e
  | .letS p _ e els => quiet ban p && quiet ban e && covered ban c els
  | .assign (.field (.var x) _) e => x == c && quiet ban e
  | e => known ban c e

/-- The fields that are assigned. -/
def writes : Rs → List String
  | .cons h t => writes h ++ writes t
  | .blk ss => writes ss
  | .semi e => writes e
  | .ite _ t e => writes t ++ writes e
  | .letS _ _ _ els => writes els
  | .assign (.field _ f) _ => [f]
  | _ => []

theorem runs_frame {ban c} {e : Rs} {r r' : Rec V} (h : Runs ban c e r r') (ok : covered ban c e = true) (x : String)
    (hx : x ∉ writes e) : r' x = r x := by
  induction h with
  | stop => rfl
  | set f e r v => simp [writes] at hx; simp [hx]
  | seq _ _ ih₁ ih₂ =>
    simp [covered, writes] at ok hx
    rw [ih₂ ok.2 hx.2, ih₁ ok.1 hx.1]
  | blk _ ih | semi _ ih => exact ih (by simpa [covered] using ok) (by simpa [writes] using hx)
  | then_ _ ih => simp [covered, writes] at ok hx; exact ih ok.1.2 hx.1
  | else_ _ ih => simp [covered, writes] at ok hx; exact ih ok.2 hx.2
  | letElse _ ih => simp [covered, writes] at ok hx; exact ih ok.2 hx
  | @other e r r' hk =>
    exfalso
    unfold covered at ok
    unfold known at hk ok
    split at ok <;> simp_all

/-! ## Whole functions -/

/-- `candidates.iter_mut().zip(e)` with `(candidate, p)`, or `candidates.iter_mut().enumerate()` with
`(p, candidate)`: the name of the candidate. -/
def loopVar (cs : String) : Rs → Rs → Option String
  | .tup (.cons (.var c) (.cons p .nil)), .mcall (.mcall (.var x) "iter_mut" .nil .nil) "zip" .nil (.cons e .nil) =>
    if x == cs && quiet [cs] e && quiet [c, cs] p then some c else none
  | .tup (.cons p (.cons (.var c) .nil)), .mcall (.mcall (.var x) "iter_mut" .nil .nil) "enumerate" .nil .nil =>
    if x == cs && quiet [c, cs] p then some c else none
  | _, _ => none

def knownAll (cs : String) : Rs → Bool
  | .nil | .cons .. | .blk _ => true
  | .forE p it b => (loopVar cs p it).isSome || quiet [cs] (.forE p it b)
  | e => quiet [cs] e

/-- What a statement may do to the slice `cs`. Its type fixes the length. A loop over the slice runs its body
at most once for each position. -/
inductive RunsAll (cs : String) : Rs → List (Rec V) → List (Rec V) → Prop
  | stop (e rs) : RunsAll cs e rs rs
  | seq {h t rs rs₁ rs₂} : RunsAll cs h rs rs₁ → RunsAll cs t rs₁ rs₂ → RunsAll cs (.cons h t) rs rs₂
  | blk {ss rs rs'} : RunsAll cs ss rs rs' → RunsAll cs (.blk ss) rs rs'
  | loop {p it b c rs rs'} : loopVar cs p it = some c → rs'.length = rs.length →
      (∀ (i : Nat) r r', rs[i]? = some r → rs'[i]? = some r' → Runs [c, cs] c b r r') → RunsAll cs (.forE p it b) rs rs'
  | other {e} (rs rs') : knownAll cs e = false → rs'.length = rs.length → RunsAll cs e rs rs'

def coveredAll (cs : String) : Rs → Bool
  | .cons h t => coveredAll cs h && coveredAll cs t
  | .blk ss => coveredAll cs ss
  | .forE p it b => match loopVar cs p it with
    | some c => covered [c, cs] c b
    | none => quiet [cs] (.forE p it b)
  | e => knownAll cs e

def writesAll : Rs → List String
  | .cons h t => writesAll h ++ writesAll t
  | .blk ss => writesAll ss
  | .forE _ _ b => writes b
  | _ => []

/-- The same length, and the fields `keep` are the same at each position. -/
def Same (keep : String → Prop) (rs rs' : List (Rec V)) : Prop :=
  rs'.length = rs.length ∧ ∀ (i : Nat) r r', rs[i]? = some r → rs'[i]? = some r' → ∀ x, keep x → r' x = r x

theorem runsAll_frame {cs} {e : Rs} {rs rs' : List (Rec V)} (h : RunsAll cs e rs rs') (ok : coveredAll cs e = true) :
    Same (· ∉ writesAll e) rs rs' := by
  induction h with
  | stop => exact ⟨rfl, fun i r r' h h' x _ => by rw [h] at h'; cases h'; rfl⟩
  | @seq h t rs rs₁ rs₂ _ _ ih₁ ih₂ =>
    simp [coveredAll] at ok
    obtain ⟨l₁, e₁⟩ := ih₁ ok.1
    obtain ⟨l₂, e₂⟩ := ih₂ ok.2
    refine ⟨l₂.trans l₁, fun i r r' hr hr' x hx => ?_⟩
    simp [writesAll] at hx
    have hi : i < rs₁.length := by rw [l₁]; exact (List.getElem?_eq_some_iff.mp hr).1
    have m := List.getElem?_eq_getElem hi
    rw [e₂ i _ _ m hr' x hx.2, e₁ i _ _ hr m x hx.1]
  | blk _ ih => exact ih (by simpa [coveredAll] using ok)
  | loop hv hl hb =>
    refine ⟨hl, fun i r r' hr hr' x hx => ?_⟩
    simp only [coveredAll, hv] at ok
    exact runs_frame (hb i r r' hr hr') ok x hx
  | other rs rs' hk hl =>
    exfalso
    unfold coveredAll at ok
    unfold knownAll at hk ok
    split at ok <;> simp_all <;> split at ok <;> simp_all

/-- What `update(&self, candidate: &mut C, hydrated: C)` or `merge` may do. -/
def UpdateMay : Rs → Rec V → Rec V → Prop
  | .fn _ (.cons _ (.cons (.param (.var c) _) (.cons (.param (.var _) _) .nil))) _ b, r, r' => Runs [c] c b r r'
  | _, _, _ => True

/-- The fields it may write. `none`: the check does not cover it. -/
def updateWrites : Rs → Option (List String)
  | .fn _ (.cons _ (.cons (.param (.var c) _) (.cons (.param (.var _) _) .nil))) _ b =>
    if covered [c] c b then some (writes b) else none
  | _ => none

/-- What `apply(&self, query: &Q, candidates: &mut [C], fetched: T)` may do. -/
def ApplyMay : Rs → List (Rec V) → List (Rec V) → Prop
  | .fn _ (.cons _ (.cons _ (.cons (.param (.var cs) _) (.cons _ .nil)))) _ b, rs, rs' => RunsAll cs b rs rs'
  | _, rs, rs' => rs'.length = rs.length

def applyWrites : Rs → Option (List String)
  | .fn _ (.cons _ (.cons _ (.cons (.param (.var cs) _) (.cons _ .nil)))) _ b =>
    if coveredAll cs b then some (writesAll b) else none
  | _ => none

theorem update_frame {f : Rs} {ws : List String} (h : updateWrites f = some ws) {r r' : Rec V} (m : UpdateMay f r r') :
    ∀ x, x ∉ ws → r' x = r x := by
  unfold updateWrites at h
  split at h
  · split at h
    · cases h; exact runs_frame m (by assumption)
    · cases h
  · cases h

theorem apply_frame {f : Rs} {ws : List String} (h : applyWrites f = some ws) {rs rs' : List (Rec V)}
    (m : ApplyMay f rs rs') : Same (· ∉ ws) rs rs' := by
  unfold applyWrites at h
  split at h
  · split at h
    · cases h; exact runsAll_frame m (by assumption)
    · cases h
  · cases h

/-- Equal fields at each position give equal columns. -/
theorem Same.column {keep : String → Prop} {rs rs' : List (Rec V)} (h : Same keep rs rs') (x : String) (hx : keep x) :
    rs'.map (· x) = rs.map (· x) := by
  apply List.ext_getElem (by simp [h.1])
  intro i h₁ h₂
  simp only [List.length_map] at h₁ h₂
  simpa using h.2 i _ _ (List.getElem?_eq_getElem h₂) (List.getElem?_eq_getElem h₁) x hx

end HydrationProof.Fields
