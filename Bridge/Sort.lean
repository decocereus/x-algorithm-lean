import Bridge.Ints
import Bridge.Allocate

/-! `sort_by` on encoded elements. -/
namespace Bridge
variable {F : Type}

theorem totalOn_map {α} (e : α → Val F) (c : Val F → Val F → Option Ordering)
    (k : α → α → Ordering) (h : ∀ a b, c (e a) (e b) = .some (k a b))
    (sw : ∀ a b, k b a = (k a b).swap)
    (tr : ∀ a b d, (k a b != .gt) = true → (k b d != .gt) = true → (k a d != .gt) = true)
    (l : List α) : totalOn c (l.map e) = true := by
  simp only [totalOn, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp, h]
  refine ⟨fun a _ b _ => ⟨rfl, by rw [sw a b, Option.map_some]; exact beq_self_eq_true _⟩, fun a _ b _ d _ => ?_⟩
  have := tr a b d
  revert this
  generalize k a b = x; generalize k b d = y; generalize k a d = z
  cases x <;> cases y <;> cases z <;> decide

/-- `sort_by` with a comparator that computes a total preorder. -/
theorem sortV_map {α} (e : α → Val F) (c : Val F → Val F → Option Ordering)
    (k : α → α → Ordering) (h : ∀ a b, c (e a) (e b) = .some (k a b))
    (sw : ∀ a b, k b a = (k a b).swap)
    (tr : ∀ a b d, (k a b != .gt) = true → (k b d != .gt) = true → (k a d != .gt) = true)
    (l : List α) :
    sortV c (l.map e) = .some ((l.mergeSort fun a b => k a b != .gt).map e) := by
  rw [sortV, totalOn_map e c k h sw tr l]
  simp only [ite_true, Option.some.injEq]
  refine (List.map_mergeSort fun a _ b _ => ?_).symm
  rw [h]
  cases k a b <;> rfl

@[rust] theorem ordV_unit (o : Ordering) (s : Env F) : rd fm s (ordV o) = .some (ordV o) := by
  cases o <;> rfl
@[rust] theorem then_ord (fm : FloatModel F) (s : Env F) (a b : Ordering) :
    M.then_ fm (ordV a) [.val (ordV b)] s = .ok (ordV (if a = .eq then b else a)) s := by
  cases a <;> simp [ordV, M.then_]
@[rust] theorem toOrd_ordV (o : Ordering) : toOrd (ordV o : Val F) = .some o := by
  cases o <;> simp [ordV, toOrd]

/-- Pairs `(remainder, index)`. -/
def remV (x : Fair.Rem) : Val F := .tup [u128V x.1, usz x.2]

theorem sort_rems (c : Val F → Val F → Option Ordering)
    (h : ∀ a b, c (remV a) (remV b) = .some (Fair.cmpR a b)) (l : List Fair.Rem) :
    sortV c (l.map remV) = .some ((Fair.sorted l).map remV) := by
  rw [sortV_map remV c Fair.cmpR h Fair.cmpR_swap (by
    intro a b d; simp only [Fair.cmpR_le]; exact Fair.le_trans a b d)]
  simp only [Fair.cmpR_le]
  rw [show (fun a b => Fair.le a b) = Fair.le from rfl, Fair.mergeSort_eq]

/-- The leftover loop: `break` at zero, else maybe one more slot for a group. -/
theorem leftover_loop (f : Val F → Env F → Res F (Val F)) (st : List Nat → Nat → Env F)
    (ds : List Nat)
    (h0 : ∀ x A, f (remV x) (st A 0) = .brk (st A 0))
    (h1 : ∀ x A L, x.2 < ds.length → A.length = ds.length → L + 1 < 2 ^ 64 →
      f (remV x) (st A (L + 1)) = .ok .unit (if A[x.2]?.getD 0 < ds[x.2]?.getD 0
        then st (A.set x.2 (A[x.2]?.getD 0 + 1)) L else st A (L + 1)))
    (xs : List Fair.Rem) (hx : ∀ x ∈ xs, x.2 < ds.length) (A : List Nat) (L : Nat)
    (hA : A.length = ds.length) (hL : L < 2 ^ 64) :
    forLoop f (xs.map remV) (st A L) = .ok .unit
      (st (Fair.bump ds (xs.map Prod.snd) A L) (Fair.left ds (xs.map Prod.snd) A L)) := by
  induction xs generalizing A L with
  | nil => rfl
  | cons x xs ih =>
    have hx' := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    cases L with
    | zero => simp only [List.map_cons, forLoop, h0, Fair.bump, Fair.left]
    | succ L =>
      simp only [List.map_cons, forLoop, h1 x A L (hx x (by simp)) hA hL, Fair.bump,
        Fair.left]
      split
      · exact ih hx' _ _ (by simp [hA]) (Nat.lt_of_succ_lt hL)
      · exact ih hx' _ _ hA hL

end Bridge
