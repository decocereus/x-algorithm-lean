import SlotProof.Slots

/-!
**The gap that the ads ask for.** `compute_spacing` from its text. It subtracts wishes as `i32`, so it needs the first four wishes to be less than 2^31 apart.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type}

/-- The first four ads want places that are less than 2^31 apart. A wish is an i32 from outside, so this is assumed. -/
def Near (place : X → Int) (ads : List X) : Prop := ∀ a ∈ ads.take 4, ∀ b ∈ ads.take 4, place b - place a < 2 ^ 31

abbrev wishV (z : Int) : Val X := .int z true
def leZ (a b : Int) : Bool := decide (a ≤ b)

theorem leInt_ints (a b : Int) : leInt (wishV a : Val X) (wishV b) = leZ a b := by
  unfold leInt leZ
  show (match some (compare a b) with | .some .gt => false | _ => true) = _
  cases h : compare a b
  · have := Int.compare_eq_lt.1 h; simp; omega
  · have := Int.compare_eq_eq.1 h; simp; omega
  · have := Int.compare_eq_gt.1 h; simp; omega

theorem sorted_ints (l : List Int) : sorted leInt (l.map wishV : List (Val X)) = (sorted leZ l).map wishV := by
  have one : ∀ (x : Int) (l : List Int), sortIn leInt (wishV x : Val X) (l.map wishV) = (sortIn leZ x l).map wishV := by
    intro x l; induction l with
    | nil => rfl
    | cons y l ih => simp only [List.map_cons, sortIn, leInt_ints, ih]; split <;> rfl
  induction l with
  | nil => rfl
  | cons x l ih => show sortIn leInt (wishV x) (sorted leInt (l.map wishV)) = _; rw [ih, one]; rfl

theorem sorted_up (l : List Int) : (sorted leZ l).Pairwise (· ≤ ·) := by
  have mem : ∀ (x y : Int) (l : List Int), y ∈ sortIn leZ x l → y = x ∨ y ∈ l := by
    intro x y l; induction l with
    | nil => simp [sortIn]
    | cons z l ih => unfold sortIn; split <;> simp <;> intro h <;> first | (rcases h with h | h | h <;> simp [h]) | (rcases h with h | h; simp [h]; rcases ih h with h | h <;> simp [h])
  have one : ∀ (x : Int) (l : List Int), l.Pairwise (· ≤ ·) → (sortIn leZ x l).Pairwise (· ≤ ·) := by
    intro x l; induction l with
    | nil => simp [sortIn]
    | cons z l ih =>
      intro h; rw [List.pairwise_cons] at h; unfold sortIn; split
      · rename_i c; have c : x ≤ z := by simpa [leZ] using c
        rw [List.pairwise_cons]; exact ⟨fun a m => by rcases List.mem_cons.1 m with rfl | m; exact c; exact Int.le_trans c (h.1 a m), List.pairwise_cons.2 h⟩
      · rename_i c; have c : z ≤ x := by simp [leZ] at c; omega
        rw [List.pairwise_cons]; exact ⟨fun a m => by rcases mem _ _ _ m with rfl | m; exact c; exact h.1 a m, ih h.2⟩
  induction l with
  | nil => exact .nil
  | cons x l ih => exact one x _ ih

/-- The neighbours in a list. -/
def pairs : List Int → List (Int × Int) | a :: b :: r => (a, b) :: pairs (b :: r) | _ => []
theorem windows_ints (l : List Int) : windows 2 (l.map wishV : List (Val X)) = (pairs l).map fun p => .list [wishV p.1, wishV p.2] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b r => simp only [List.map_cons] at ih ⊢; rw [windows, ih]; simp [pairs, Val.borrow]
theorem pairs_in {l : List Int} (h : l.Pairwise (· ≤ ·)) {p} (m : p ∈ pairs l) : p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≤ p.2 := by
  induction l with
  | nil => simp [pairs] at m
  | cons a l ih => cases l with
    | nil => simp [pairs] at m
    | cons b r =>
      rw [List.pairwise_cons] at h
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨by simp, by simp, h.1 b (by simp)⟩
      · have := ih h.2 m; exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2.1, this.2.2⟩

/-- The least of some numbers is one of them. -/
theorem least_nats (l : List Nat) (o : Option Nat) : ∃ r : Option Nat, least .lt (l.map nat : List (Val X)) (o.map nat) = .ok (opt (r.map nat)) ∧ ∀ v, r = some v → v ∈ l ∨ o = some v := by
  induction l generalizing o with
  | nil => exact ⟨o, rfl, fun v h => .inr h⟩
  | cons a l ih => cases o with
    | none => obtain ⟨r, h, k⟩ := ih (some a); exact ⟨r, h, fun v e => .inl (by rcases k v e with k | k; simp [k]; simp at k; simp [k])⟩
    | some b =>
      have e : ∀ o', (if o' = Ordering.lt then (nat a : Val X) else nat b) = nat (if o' = .lt then a else b) := by intro o'; split <;> rfl
      obtain ⟨r, h, k⟩ := ih (some (if compare (a : Int) (b : Int) = .lt then a else b))
      refine ⟨r, ?_, fun v e => ?_⟩
      · rw [← h]; show least .lt (l.map nat) (.some (if compare (a : Int) (b : Int) = .lt then nat a else nat b)) = _; rw [e]; rfl
      · rcases k v e with k | k
        · simp [k]
        · split at k <;> simp at k <;> simp [k]

theorem cast_up {z : Int} (h0 : 0 ≤ z) (h : z < 2 ^ 31) (R : Reads X) : castTo R "usize" (.int z true) = .ok (nat z.toNat) := by
  show (.ok (.int (z % 2 ^ 64) false) : Res (Val X)) = _
  rw [Int.emod_eq_of_lt h0 (by omega)]; show _ = (.ok (.int ((z.toNat : Nat) : Int) false) : Res (Val X)); rw [Int.toNat_of_nonneg h0]
theorem small_wish {z : Int} (h0 : 0 ≤ z) (h : z < 2 ^ 31) : small z true = (.ok (wishV z) : Res (Val X)) := by
  unfold small; rw [ite_eq_left rfl, ite_eq_right (by omega)]

theorem leave_wishes (l : List Int) : leave (.list (l.map wishV) : Val X) = .list (l.map wishV) := leave_free (by simp only [Val.holds]; exact free_each.2 fun v m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; rfl)
theorem borrow_wishes (l : List Int) : borrows (l.map wishV : List (Val X)) = l.map wishV := looks_free _ (free_each.2 fun v m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; rfl)

/-- What the closures of `compute_spacing` give. -/
def wishOf (place : X → Int) : Val X → Val X | .load x => wishV (place x) | _ => .none
def apart2 : Val X → Val X | .list [.int a _, .int b _] => nat (b - a).toNat | _ => .none
def above0 : Val X → Bool | .int a _ => decide (0 < a) | _ => false

variable {R : Reads X} {place : X → Int} (W : Typed R place)
include W

/-- **`compute_spacing` gives a gap of at least 3.** -/
theorem spacing_runs {ads : List X} (N : Near place ads) (n : Nat) (f : Frame X) (s : St X) :
    ∃ (g : Nat) (v : Val X), 3 ≤ g ∧ g < 2 ^ 31 ∧ runText (eval published R (n+40)) "" "util" Src.computeSpacing [.list (ads.map .load)] (f :: s) = .ok (.struct "AdSpacing" [("requested", nat g), ("min", v)]) (f :: s) := by
  simp only [Src.computeSpacing]
  by_cases h : ads.length < 2
  · have h' : (ads.length : Int) < 2 := by omega
    exact ⟨3, .int 2 false, by omega, by omega, by sums [List.length_map, h']⟩
  have h' : ¬ (ads.length : Int) < 2 := by omega
  let Z := sorted leZ ((ads.take 4).map place)
  have hZ : ∀ z ∈ Z, ∃ a ∈ ads.take 4, place a = z := fun z m => by
    have := (sorted_perm leZ ((ads.take 4).map place)).mem_iff.1 m; exact List.mem_map.1 this
  let D := (pairs Z).map fun p => (p.2 - p.1).toNat
  have hD : ∀ p ∈ pairs Z, 0 ≤ p.2 - p.1 ∧ p.2 - p.1 < 2 ^ 31 := fun p m => by
    have := pairs_in (sorted_up _) m
    obtain ⟨a, ha, e⟩ := hZ _ this.1
    obtain ⟨b, hb, e'⟩ := hZ _ this.2.1
    exact ⟨by omega, by rw [← e, ← e']; exact N a ha b hb⟩
  obtain ⟨r, hr, inR⟩ := least_nats (X := X) (D.filter fun d => decide (0 < d)) none
  have small_ : ∀ v, r = some v → v < 2 ^ 31 := fun v e => by
    rcases inR v e with m | m
    · obtain ⟨p, mp, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1; have := hD p mp; omega
    · cases m
  have m1 : ((ads.take 4).map Val.load).map (wishOf place) = ((ads.take 4).map place).map wishV := by rw [List.map_map, List.map_map]; rfl
  have m2 : ((pairs Z).map fun p => (.list [wishV p.1, wishV p.2] : Val X)).map apart2 = D.map nat := by simp [D, apart2]
  have m3 : (D.map nat : List (Val X)).filter above0 = (D.filter fun d => decide (0 < d)).map nat := by
    rw [List.filter_map]; congr 1; apply List.filter_congr; intro d _; simp [above0]
  sums [List.length_map, h', ← List.map_take]
  rw [mapM_all (g := wishOf place), m1]
  · sums [sorted_ints, leave_wishes, borrow_wishes]
    rw [show sorted leZ ((ads.take 4).map place) = Z from rfl]
    sums [windows_ints]
    rw [mapM_all (g := apart2), m2]
    · sums [ite_true]
      rw [split_all (b := above0), m3]
      · have hr : least .lt ((D.filter fun d => decide (0 < d)).map nat : List (Val X)) .none = .ok (opt (r.map nat)) := hr
        sums [hr]
        cases r with
        | none => exact ⟨3, .int 2 false, by omega, by omega, by sums [ite_true]⟩
        | some v =>
          have := small_ v rfl
          by_cases c : 3 ≤ v
          · have c' : (3 : Int) ≤ (v : Int) := by omega
            exact ⟨v, _, c, by omega, by sums [c', Int.cast_ofNat_Int]; rfl⟩
          · have c' : ¬ (3 : Int) ≤ (v : Int) := by omega
            exact ⟨3, .int 2 false, by omega, by omega, by sums [c', Int.cast_ofNat_Int]⟩
      · intro v m; obtain ⟨d, -, rfl⟩ := List.mem_map.1 m; sums [above0]
    · intro v m; obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
      have := hD p mp
      sums [apart2, small_wish this.1 this.2, cast_up this.1 this.2, List.getElem?_cons_zero, List.getElem?_cons_succ]
  · intro v m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; sums [W.wish x, wishOf]

end SlotProof
