import Bridge.Sort

/-! `fair_share_counts`, run from its source, computes `ForYou.allocate`. -/
namespace Bridge
open Src
variable {F : Type}

/-- Loop state: `alloc`, `remainders`, `assigned`. -/
abbrev Split := List Nat × List Fair.Rem × Nat
def splitEnv (ds : List Nat) (b : Nat) (t : Split) : Env F :=
  [("assigned", usz t.2.2), ("remainders", .list (t.2.1.map remV)), ("alloc", .list (t.1.map usz)),
   ("budget_u", u128V b), ("total", u128V ds.sum), ("total", usz ds.sum), ("budget", usz b),
   ("counts", .list (ds.map usz))]
def splitStep (b n : Nat) (t : Split) (x : Nat × Nat) : Split :=
  (t.1 ++ [x.1 * b / n], t.2.1 ++ [(x.1 * b % n, x.2)], t.2.2 + x.1 * b / n)

/-- State of the second loop: `alloc` and `leftover`. -/
def leftEnv (ds : List Nat) (b : Nat) (A : List Nat) (L : Nat) : Env F :=
  ("leftover", usz L) :: splitEnv ds b (A, Fair.sorted (Fair.rems ds b), (Fair.floors ds b).sum)

theorem split_fold (b n : Nat) (l : List (Nat × Nat)) (t : Split) :
    l.foldl (splitStep b n) t = (t.1 ++ l.map fun x => x.1 * b / n,
      t.2.1 ++ l.map fun x => (x.1 * b % n, x.2), t.2.2 + (l.map fun x => x.1 * b / n).sum) := by
  induction l generalizing t with
  | nil => simp
  | cons x l ih => simp [ih, splitStep, Nat.add_assoc]

theorem split_total (ds : List Nat) (b : Nat) :
    ds.zipIdx.foldl (splitStep b ds.sum) ([], [], 0) =
      (Fair.floors ds b, Fair.rems ds b, (Fair.floors ds b).sum) := by
  have : (ds.zipIdx.map fun x => x.1 * b / ds.sum) = Fair.floors ds b := by
    have := congrArg (List.map fun d => d * b / ds.sum) (List.zipIdx_map_fst 0 ds)
    rwa [List.map_map] at this
  rw [split_fold, this]
  simp [Fair.rems]

theorem enum_usz (ds : List Nat) :
    ((ds.map usz).zipIdx.map fun x => Val.tup [usz x.2, x.1] : List (Val F)) =
      ds.zipIdx.map fun x => .tup [usz x.2, usz x.1] := by
  rw [List.zipIdx_map, List.map_map]; rfl

def fairFn (fm : FloatModel F) := callFn { fm } "Self" fairShareCounts

theorem fairShare_eq (fm : FloatModel F) (ds : List Nat) (b : Nat) (s : Env F)
    (hs : ds.sum < 2 ^ 64) (hb : b < 2 ^ 64) :
    fairFn fm [.val (.list (ds.map usz)), .val (usz b)] s =
      .ok (.list ((ForYou.allocate ds b).map usz)) s := by
  obtain ⟨v, h1, h2⟩ := sum_usz fm [("budget", usz b), ("counts", .list (ds.map usz))] ds hs
  by_cases hf : ds.sum ≤ b
  · have : ForYou.allocate ds b = ds := by simp [ForYou.allocate, hf]
    rw [this]
    simp [fairFn, rust, fairShareCounts, h1, h2, hf]
  have c1 := cast_u128 fm ds.sum hs
  have c2 := cast_u128 fm b hb
  have h0 : ds.sum ≠ 0 := by omega
  simp [fairFn, rust, fairShareCounts, h1, h2, hf, h0, c1, c2]
  rw [show [("assigned", usz 0), ("remainders", .list []), ("alloc", .list []),
      ("budget_u", u128V b), ("total", u128V ds.sum), ("total", usz ds.sum), ("budget", usz b),
      ("counts", .list (ds.map usz))] = (splitEnv ds b ([], [], 0) : Env F) from rfl,
    enum_usz, forLoop_inv (st := splitEnv ds b) (step := splitStep b ds.sum)
    (Inv := fun t l => t.2.2 + (l.map fun x => x.1 * b / ds.sum).sum < 2 ^ 64 ∧
      ∀ x ∈ l, x.1 < 2 ^ 64)]
  · rw [split_total, splitEnv]
    simp [rust]
    rw [sort_rems _ (by intro a b; simp [cmpOf, rust, remV, Fair.cmpR])]
    have hle := Fair.floors_le ds b
    simp [rust, sub_usz fm _ _ _ hle hb]
    rw [show ("leftover", usz (b - (Fair.floors ds b).sum)) ::
        [("assigned", usz (Fair.floors ds b).sum),
          ("remainders", .list ((Fair.sorted (Fair.rems ds b)).map remV)),
          ("alloc", .list ((Fair.floors ds b).map usz)),
          ("budget_u", u128V b), ("total", u128V ds.sum), ("total", usz ds.sum),
          ("budget", usz b), ("counts", .list (ds.map usz))] =
        (leftEnv ds b (Fair.floors ds b) (b - (Fair.floors ds b).sum) : Env F) from rfl,
      leftover_loop (st := leftEnv ds b) (ds := ds)]
    · rw [Fair.bump_allocate ds b (by omega)]
      simp [rust, leftEnv, splitEnv]
    · intro x A
      simp [rust, leftEnv, splitEnv, remV]
    · rintro ⟨r, i⟩ A L hi hA hL
      simp only at hi
      have hi' : i < A.length := by omega
      have hs := Nat.lt_of_le_of_lt (Fair.le_sum (List.getElem_mem hi)) hs
      by_cases hc : A[i] < ds[i]
      · simp [rust, leftEnv, splitEnv, remV, hi, hi', hc, succ_usz fm _ _ (by omega : A[i] + 1 < 2 ^ 64),
          pred_usz fm _ _ hL]
      · simp [rust, leftEnv, splitEnv, remV, hi, hi', hc]
    · intro x hx
      obtain ⟨⟨d, i⟩, hd, rfl⟩ := List.mem_map.mp ((Fair.sorted_perm _).mem_iff.mp hx)
      exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hd)).1
    · simp [Fair.floors]
    · omega
  · rintro ⟨A, R, k⟩ ⟨d, i⟩ l ⟨h3, h4⟩
    simp only [List.map_cons, List.sum_cons, -Nat.reducePow] at h3
    have hd : d < 2 ^ 64 := h4 (d, i) (by simp)
    have h5 : d * b / ds.sum < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) h3
    have h6 : k + d * b / ds.sum < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) h3
    have h7 : d * b < 2 ^ 128 := by
      calc d * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hd hb
        _ = 2 ^ 128 := by rw [← Nat.pow_add]
    have h8 : 0 < ds.sum := by omega
    refine ⟨?_, by simpa only [splitStep, Nat.add_assoc, -Nat.reducePow] using h3, fun x hx => h4 x (List.mem_cons_of_mem _ hx)⟩
    simp [rust, splitEnv, splitStep, remV, cast_u128 fm d hd, mul_u128 fm _ d b hd hb,
      div_u128 fm _ _ _ h7 h8, mod_u128 fm _ _ _ h7 h8, cast_usz fm _ h5, add_usz fm _ _ _ h6]
  · have := split_total ds b
    rw [split_fold] at this
    simp only [Prod.mk.injEq, Nat.zero_add] at this
    refine ⟨?_, fun x hx => ?_⟩
    · show 0 + _ < _
      rw [Nat.zero_add, this.2.2]
      exact Nat.lt_of_le_of_lt (Fair.floors_le ds b) hb
    · have hm : x.1 ∈ ds := by
        rw [← List.zipIdx_map_fst 0 ds]; exact List.mem_map_of_mem hx
      exact Nat.lt_of_le_of_lt (Fair.le_sum hm) hs

theorem fairShare_source (fm : FloatModel F) (ds : List Nat) (b : Nat)
    (hs : ds.sum < 2 ^ 64) (hb : b < 2 ^ 64) :
    run { fm } fairShareCounts [.list (ds.map usz), usz b] =
      .some (.list ((ForYou.allocate ds b).map usz)) := by
  have h := fairShare_eq fm ds b [] hs hb
  rw [fairFn] at h
  rw [run, List.map_cons, List.map_cons, List.map_nil, h]

end Bridge
