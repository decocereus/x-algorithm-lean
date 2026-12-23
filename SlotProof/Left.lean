import SlotProof.End

/-!
**`build_non_selected` for a feed with ads**, from its text.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} {R : Reads X}

/-- `impression_id` is an `int64`. -/
def Named (R : Reads X) (key : X → Int) : Prop := ∀ x, (R.field (.load x) "impression_id").borrow = .int (key x) true

theorem search_all {f : Fun X} {b : Val X → Bool} {l : List (Val X)} {s : St X} (h : ∀ v ∈ l, f [v] s = .ok (.bool (b v)) s) (k : Nat) :
    search f false k l s = .ok ((l.findIdx? b).bind fun i => l[i]?.map fun v => (i + k, v.borrow)) s := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    show (do if ← truth (← f [v]) then pure (.some (k, v.borrow)) else search f false (k+1) l : M X (Option (Nat × Val X))) s = _
    have hv := h v (by simp)
    generalize f [v] = m at hv
    have hv : (m : M X (Val X)) s = _ := hv
    rw [run_bind, hv]; dsimp only; rw [run_bind, run_truth]; dsimp only
    rw [List.findIdx?_cons]
    cases hb : b v with
    | true => simp [run_pure]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih (fun v m => h v (by simp [m]))]
      cases l.findIdx? b <;> simp [Nat.add_assoc, Nat.add_comm 1]

theorem erase_map {α β : Type} (f : α → β) (l : List α) (i : Nat) : (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => simp [ih]

/-- One turn of the first loop. -/
theorem takes_out {key : X → Int} (N : Named R key) {v : Val X} (h : Shows R v) (xs : List X) (dp sel : Val X) (n : Nat) (s : St X) :
    inBlock (do bindTo (.var "item") v.borrow; let _ ← eval published R (n+20) leftText; pure ()) (⟨[("dropped_posts", dp), ("dropped_ads", .list (xs.map .load)), ("selected", sel)], "", "selector"⟩ :: s) =
      .ok () (⟨[("dropped_posts", dp), ("dropped_ads", .list ((leftOver key xs (adV v).toList).map .load)), ("selected", sel)], "", "selector"⟩ :: s) := by
  cases h with
  | tidy t no => rw [no]; exact no_ad t (n+10) _ s
  | ad z sg x kind =>
    simp only [leftText, Src.buildNonSelected]
    have key_x := N x
    let b : Val X → Bool := fun v => match v with | .load d => decide (key d = key x) | _ => false
    have cut : leftOver key xs [x] = xs.eraseP (b ∘ .load) := by
      show xs.eraseP _ = _; congr 1
    show _ = Out.ok () (⟨[("dropped_posts", dp), ("dropped_ads", .list ((leftOver key xs [x]).map .load)), ("selected", sel)], "", "selector"⟩ :: s)
    rw [cut, List.eraseP_eq_eraseIdx]
    sums [borrowFields, anyField, leave_free, fieldOf, key_x]
    rw [search_all (b := b)]
    · rw [List.findIdx?_map]
      cases hi : xs.findIdx? (b ∘ .load) with
      | none => simp only [Option.bind_none]; sums [ite_true]
      | some i =>
        have lt := (List.findIdx?_eq_some_iff_findIdx_eq.1 hi).1
        obtain ⟨d, hd⟩ : ∃ d, xs[i]? = some d := ⟨_, List.getElem?_eq_getElem lt⟩
        have hd' : (xs.map (Val.load : X → Val X))[i]? = some (.load d) := by rw [List.getElem?_map, hd]; rfl
        simp only [Option.bind_some, hd', Option.map_some, Nat.add_zero]
        sums [hd, erase_map]
    · intro v m
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 m
      have key_d := N d
      sums [key_d, key_x, b]

def blankV : Val X := placedAt 0 "Item::Post" .blank false
def adLeft (x : X) : Val X := placedAt 0 "Item::Ad" (.load x) false

/-- The body of the second loop. -/
def pushText : Rs := match Src.buildNonSelected with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons (.forE _ _ b) _)))) => b
  | _ => .nil

/-- **`build_non_selected`**: a blank post for each post that is gone, then the ads that are left over. -/
theorem left_runs {key : X → Int} (N : Named R key) {vs : List (Val X)} (h : ∀ v ∈ vs, Shows R v) (d : Nat) (xs : List X) (few : d + xs.length < 2 ^ 62) (f : Frame X) (s : St X) (n : Nat) :
    runText (eval published R (n+30)) "" "selector" Src.buildNonSelected [nat d, .list (xs.map .load), .list (borrows vs)] (f :: s) =
      .ok (.list (List.replicate d blankV ++ (leftOver key xs (vs.filterMap adV)).map adLeft)) (f :: s) := by
  let E : List X → St X := fun l => ⟨[("dropped_posts", nat d), ("dropped_ads", .list (l.map .load)), ("selected", .list (borrows vs))], "", "selector"⟩ :: f :: s
  have go : loop (fun v => do bindTo (.var "item") v; let _ ← eval published R (n+28) leftText; pure ()) (borrows vs) (E xs) = .ok .unit (E (leftOver key xs (vs.filterMap adV))) := by
    refine loop_inv (fun i => E (leftOver key xs ((vs.take i).filterMap adV))) rfl ?_ ?_
    · intro i a ha
      rw [borrows_map, List.getElem?_map] at ha
      cases hv : vs[i]? with
      | none => simp [hv] at ha
      | some v =>
        rw [hv] at ha; injection ha with ha; subst ha
        have := takes_out N (h v (List.mem_of_getElem? hv)) (leftOver key xs ((vs.take i).filterMap adV)) (nat d) (.list (borrows vs)) (n+8) (f :: s)
        refine this.trans ?_
        dsimp only [E]
        rw [List.take_add_one, hv, List.filterMap_append]
        unfold leftOver
        rw [List.foldl_append]
        cases hp : adV v <;> simp [hp]
    · rw [borrows_map, List.length_map, List.take_length]
  have le := (leftOver_sub key xs (vs.filterMap adV)).length_le
  simp only [leftText, Src.buildNonSelected, E] at go
  generalize leftOver key xs (vs.filterMap adV) = rest at *
  have e1 : (small ((d : Int) + (rest.length : Int)) false : Res (Val X)) = .ok (nat (d + rest.length)) := small_is (by omega) (by omega)
  let F : Nat → St X := fun k => ⟨[("non_selected", .list (List.replicate k blankV)), ("dropped_posts", nat d), ("dropped_ads", .list (rest.map .load)), ("selected", .list (borrows vs))], "", "selector"⟩ :: f :: s
  have push : loop (fun v => do bindTo .wild v; let _ ← eval published R (n+28) pushText; pure ()) ((List.range d).map nat) (F 0) = .ok .unit (F d) := by
    refine loop_inv F rfl ?_ (by rw [List.length_map, List.length_range])
    intro i a _
    simp only [F, pushText, Src.buildNonSelected]
    sums [List.replicate_succ', blankV]
  simp only [pushText, Src.buildNonSelected, F, List.replicate_zero] at push
  simp only [Src.buildNonSelected]
  sums [free_borrows, go, ↓run_range, List.length_map, e1, items_upTo, push]
  rw [mapM_all (g := fun v => match v with | .load x => adLeft x | _ => .none)]
  · sums [List.map_map]
    rfl
  · intro v m
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
    sums [adLeft]
end SlotProof
