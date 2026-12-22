import GuardProof.Bits
import GuardProof.Contexts
import GuardProof.Convert
import DecisionProof.Round

/-!
# The engine's `World`, filled with the runs of the guards

`DecisionEngine.lean` runs `engine.rs` in a `World` whose functions are arbitrary and assumes that they
agree with `Visibility.lean`. Here `World` is given: each function that `compiled.rs`, `predicates.rs` or
`viewer.rs` defines is what the text of that function returns in `GuardProof`. The assumptions `Reads`,
`Sees` and the shape that `GuardRight.of_guard` asks for are then theorems.
-/
namespace GuardProof
open Visibility
set_option autoImplicit false

/-- A call has at most one result. -/
theorem runs_unique {f : String} {vs : List Val} {v v' : Val} (h : Runs f vs v) (h' : Runs f vs v') : v = v' := by
  obtain ⟨k, h⟩ := h; obtain ⟨k', h'⟩ := h'
  have a := h k'; have b := h' k
  rw [Nat.add_comm] at a; rw [a] at b; exact Option.some.inj b

open Classical in
/-- What `f(vs)` returns, or `()` if it returns nothing. -/
noncomputable def ret (f : String) (vs : List Val) : Val := if h : ∃ v, Runs f vs v then h.choose else .tup []
theorem ret_eq {f : String} {vs : List Val} {v : Val} (h : Runs f vs v) : ret f vs = v := by
  have e : ∃ v, Runs f vs v := ⟨v, h⟩
  rw [ret, dite_eq_left e]; exact runs_unique e.choose_spec h

/-! ## The way back -/

mutual
/-- A value in the notation of the engine's evaluator. `conv` undoes it. -/
def back : Val → TVal
  | .int n => .nat n
  | .i32 n => if 0 ≤ n then .ctor "i32" [.nat n.toNat] else .ctor "-i32" [.nat (-n).toNat]
  | .bool b => .bool b
  | .str s => .str s
  | .list vs => .list (backs vs)
  | .tup vs => .tup (backs vs)
  | .opt none => .ctor "None" []
  | .opt (some v) => .ctor "Some" [back v]
  | .data _ n fs => match fs with
    | [] => .ctor n []
    | [(f, v)] => if f = "0" then .ctor n [back v] else .struct n [(f, back v)]
    | (f, v) :: g :: fs => .struct n ((f, back v) :: backFields (g :: fs))
  | .fn _ | .pred _ => .tup []
def backs : List Val → List TVal
  | [] => []
  | v :: vs => back v :: backs vs
def backFields : List (String × Val) → List (String × TVal)
  | [] => []
  | (f, v) :: fs => (f, back v) :: backFields fs
end

variable (w : World) (k : Matcher)

def Good (v : Val) : Prop := conv w k (back v) = v
def okName (n : String) : Bool := n != "None" && n != "Some" && n != "i32" && n != "-i32" &&
  n != "NotificationMutedKeywords" && (TimelineProof.assoc n TimelineProof.labels).isNone

variable {w k}
theorem good_int (n : Nat) : Good w k (.int n) := rfl
theorem good_bool (b : Bool) : Good w k (.bool b) := rfl
theorem good_str (s : String) : Good w k (.str s) := rfl
theorem good_i32 (n : Int) : Good w k (.i32 n) := by
  unfold Good back; split
  · next h =>
    show Val.i32 (1 * (n.toNat : Int)) = _
    rw [Int.one_mul, Int.toNat_of_nonneg h]
  · next h =>
    show Val.i32 (-1 * ((-n).toNat : Int)) = _
    rw [Int.toNat_of_nonneg (by omega)]; congr 1; omega
theorem good_list {vs : List Val} (h : ∀ v ∈ vs, Good w k v) : Good w k (.list vs) := by
  have : convs w k (backs vs) = vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => rw [backs, convs, h v (List.mem_cons_self ..), ih fun v m => h v (List.mem_cons_of_mem _ m)]
  rw [Good, back, conv, this]
theorem good_opt {α} {f : α → Val} {o : Option α} (h : ∀ a, Good w k (f a)) : Good w k (optV f o) := by
  cases o with
  | none => rfl
  | some a => show Val.opt (some (conv w k (back (f a)))) = _; rw [h a]; rfl
theorem good_fields {fs : List (String × Val)} (h : ∀ f ∈ fs, Good w k f.2) : convFields w k (backFields fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨f, v⟩ := f
    rw [backFields, convFields, h _ (List.mem_cons_self ..), ih fun v m => h v (List.mem_cons_of_mem _ m)]
theorem good_data {t n : String} {fs : List (String × Val)} (o : okName n = true) (e : TimelineProof.enumOf n = t)
    (h : ∀ f ∈ fs, Good w k f.2) : Good w k (.data t n fs) := by
  simp only [okName, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at o
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, m⟩, l⟩ := o
  have ct (vs : List Val) : convCtor w n vs = .data t n (numbered vs) := by
    simp only [convCtor, a, b, c, d, ite_false, l, e]
  have st (gs : List (String × TVal)) : conv w k (.struct n gs) = .data t n (convFields w k gs) := by
    simp only [conv, m, ite_false, e]
  match fs with
  | [] => exact ct []
  | [(f, v)] =>
    have g := h _ (List.mem_cons_self ..)
    simp only [Good, back]
    split
    · next z => subst z; rw [conv, ct, convs, convs, g]; rfl
    · rw [st, convFields, convFields, g]
  | (f, v) :: g :: fs =>
    show conv w k (.struct n (backFields ((f, v) :: g :: fs))) = _
    rw [st, good_fields h]
end GuardProof
