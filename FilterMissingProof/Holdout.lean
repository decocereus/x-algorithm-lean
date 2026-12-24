import FilterMissingProof.SourceHoldout
import FilterMissingProof.Common

/-!
# `FavHoldoutFilter` and `InventoryHoldoutFilter`

Both remove a post if a number below 100 made of the original post's ID and the viewer's ID is less than a percentage. The first takes the percentage from the like count, the
second from the kind of post.

**Missing data.** Without a like count the first percentage is 0, so the post is kept. Without a repost ID and a parent ID the second filter takes the post for an original one.

`holdout_bucket` is any function `bucket` here. It uses `rotate_left`, `^` and hexadecimal numbers, which the reader does not have. Nothing below needs its value.
-/
namespace FilterMissing
open Bridge
variable {F : Type}

def original (c : Cand F) : Nat := c.retweeted_tweet_id.getD c.tweet_id

def bucketFn (bucket : Nat → Nat → Nat) : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val (.int .u64 a), .val (.int .u64 b)] => .ok (u64 (bucket a.toNat b.toNat)) s
  | _ => .stuck "holdout_bucket"
theorem bucket_eq (bucket : Nat → Nat → Nat) (a b : Nat) (s : Env F) : bucketFn bucket [.val (u64 a), .val (u64 b)] s = .ok (u64 (bucket a b)) s := by
  simp [bucketFn, u64]

def heldFn (fm : FloatModel F) (bucket : Nat → Nat → Nat) := callFn { fm, fns := [("Self::holdout_bucket", bucketFn bucket)] } "Self" Src.isHeldOut
/-- **`is_held_out`.** -/
theorem held_eq (fm : FloatModel F) (bucket : Nat → Nat → Nat) (a b p : Nat) (h : p < 2 ^ 64) (s : Env F) :
    heldFn fm bucket [.val (u64 a), .val (u64 b), .val (u32V p)] s = .ok (.bool (decide (bucket a b < p))) s := by
  have c := cast_u32 fm p h
  simp [heldFn, rust, Src.isHeldOut, bucket_eq, c]

/-! ## By like count -/

/-- `STEPS`: more likes than the first number give the percentage in the second. -/
def steps : List (Int × Nat) :=
  [(10000, 15), (5000, 15), (3000, 15), (2000, 14), (1500, 13), (1000, 13), (750, 12), (500, 11), (300, 10), (200, 9), (150, 8), (100, 7), (75, 7), (50, 6), (30, 6),
   (20, 5), (15, 5), (10, 5), (7, 4), (5, 4), (3, 3), (2, 3), (1, 2)]
def stepV (a : Int × Nat) : Val F := .tup [.int .lit a.1, .int .lit a.2]

/-- The parsed constant has these steps. -/
theorem steps_text (fm : FloatModel F) :
    (match Src.favSteps with | .const _ _ e => eval { fm } e [] | _ => .stuck "const") = .ok (.list (steps.map stepV)) [] := by
  simp [rust, Src.favSteps, steps, stepV]

/-- The percentage for `n` likes. -/
def pct (n : Int) : Nat := if n ≤ 1 then 0 else ((steps.find? fun a => decide (a.1 < n)).map (·.2)).getD 0

theorem steps_small : ∀ a ∈ steps, a.2 < 128 := by decide
theorem pct_small (n : Int) : pct n < 128 := by
  unfold pct
  split
  · decide
  · cases h : steps.find? fun a => decide (a.1 < n) with
    | none => decide
    | some a => exact steps_small a (List.mem_of_find?_eq_some h)

/-- A small literal fits the return type `u32`. -/
theorem fits_u32 (n : Nat) (h : n < 128) : IntTy.u32.fits (n : Int) = true :=
  (IntTy.fits_iff .u32 n).mpr ⟨by simp [IntTy.lo], by simp only [IntTy.hi]; omega⟩

def pctFn (fm : FloatModel F) := callFn { fm, consts := [("Self::STEPS", .list (steps.map stepV))] } "Self" Src.favHoldoutPercent
/-- **`holdout_percent`**, for any like count and for none. -/
theorem pct_eq (fm : FloatModel F) (x : Option Int) (s : Env F) : pctFn fm [.val (optV i64V x)] s = .ok (u32V (pct (x.getD 0))) s := by
  have zero : IntTy.u32.fits 0 = true := by decide
  cases x with
  | none =>
    have p0 : pct 0 = 0 := rfl
    simp [pctFn, rust, Src.favHoldoutPercent, zero, p0, u32V]
  | some n =>
    by_cases h : n ≤ 1
    · have p0 : pct n = 0 := by simp [pct, h]
      simp [pctFn, rust, Src.favHoldoutPercent, i64V, h, zero, p0, u32V]
    · simp [pctFn, rust, Src.favHoldoutPercent, i64V, h]
      rw [forLoop_find _ stepV (fun a => decide (a.1 < n)) (fun a => .int .lit a.2)]
      · cases k : steps.find? fun a => decide (a.1 < n) with
        | none =>
          have p : pct n = 0 := by simp [pct, h, k]
          simp [rust, zero, p, u32V]
        | some a =>
          have p : pct n = a.2 := by simp [pct, h, k]
          have l := fits_u32 a.2 (steps_small a (List.mem_of_find?_eq_some k))
          simp [rust, l, p, u32V]
      · rintro ⟨a, b⟩ _
        by_cases k : a < n <;> simp [rust, stepV, k]

/-- The post is kept: its number is not below the percentage. -/
def favKept (bucket : Nat → Nat → Nat) (viewer : Nat) (favs : Cand F → Option Int) (c : Cand F) : Bool :=
  !decide (bucket (original c) viewer < pct ((favs c).getD 0))

def favCtx (fm : FloatModel F) (bucket : Nat → Nat → Nat) : Ctx F :=
  { pctx fm [("Self::holdout_percent", pctFn fm), ("InventoryHoldoutFilter::is_held_out", heldFn fm bucket)] with
    meths := [("get_original_tweet_id", false, originalFn fm)] }

/-- **`FavHoldoutFilter::filter`**, for all posts. `favs` gives the field `fav_count`. -/
theorem favHoldout_source (fm : FloatModel F) (bucket : Nat → Nat → Nat) (q : Query F) (cs : List (Cand F)) (favs : Cand F → Option Int)
    (hf : ∀ c ∈ cs, assoc "fav_count" c.rest = .some (optV i64V (favs c))) :
    runFilter (favCtx fm bucket) Src.favHoldoutFilter q cs = .some (keeps (favKept bucket q.user_id favs) cs) := by
  simp [runFilter, favCtx, rust, Src.favHoldoutFilter]
  rw [partition_eq fm cs (favKept bucket q.user_id favs)]
  · simp [rust]
  · intro c hc
    have small : pct ((favs c).getD 0) < 2 ^ 64 := Nat.lt_trans (pct_small _) (by decide)
    simp [rust, hf c hc, pct_eq, held_eq _ _ _ _ _ small, favKept, original]
    -- Both sides are one comparison. Only the proofs that it can be decided differ, and `simp` does not unfold those.
    exact decide_eq_decide.mpr Iff.rfl

/-- **Kept without a like count.** Both for a failed lookup and for a post that has none, the percentage is 0, and no number is below 0. -/
theorem no_favs_kept (bucket : Nat → Nat → Nat) (viewer : Nat) (favs : Cand F → Option Int) (c : Cand F) (h : favs c = .none) : favKept bucket viewer favs c = true := by
  have p : pct 0 = 0 := rfl
  simp [favKept, h, p]

/-! ## By kind of post -/

/-- `PostKind::of`, by the name of the variant. -/
def kind (c : Cand F) : String :=
  if c.retweeted_tweet_id.isSome then "PostKind::Retweet" else if c.in_reply_to_tweet_id.isSome then "PostKind::Reply" else "PostKind::Original"
def kindFn (fm : FloatModel F) := callFn { fm } "PostKind" Src.postKindOf
theorem kind_eq (fm : FloatModel F) (c : Cand F) (s : Env F) : kindFn fm [.val c.enc] s = .ok (.str (kind c)) s := by
  cases a : c.retweeted_tweet_id <;> cases b : c.in_reply_to_tweet_id <;> simp [kindFn, rust, Src.postKindOf, kind, a, b]

/-- The percentage of a post, given the three settings. -/
def share (o r t : Nat) (c : Cand F) : Nat :=
  if c.retweeted_tweet_id.isSome then min t 100 else if c.in_reply_to_tweet_id.isSome then min r 100 else min o 100
def inventoryKept (bucket : Nat → Nat → Nat) (viewer o r t : Nat) (c : Cand F) : Bool := !decide (bucket (original c) viewer < share o r t c)

theorem min_100 (fm : FloatModel F) (n : Nat) (s : Env F) : M.min fm (u32V n) [.val (.int .lit 100)] s = .ok (u32V (min n 100)) s := by
  have e : (if (100 : Int) < (n : Int) then (100 : Int) else (n : Int)) = ((min n 100 : Nat) : Int) := by split <;> omega
  simp only [u32V, M.min, unify, reduceCtorEq, ite_false, ite_true, Option.map_some, need, e]

def inventoryCtx (fm : FloatModel F) (bucket : Nat → Nat → Nat) : Ctx F :=
  { pctx fm [("PostKind::of", kindFn fm), ("Self::is_held_out", heldFn fm bucket)] with meths := [("get_original_tweet_id", false, originalFn fm)] }

/-- **`InventoryHoldoutFilter::filter`**, for all posts and settings. -/
theorem inventoryHoldout_source (fm : FloatModel F) (bucket : Nat → Nat → Nat) (q : Query F) (cs : List (Cand F)) (o r t : Nat)
    (ho : assoc "InventoryHoldoutOriginalsPercent" q.params = .some (u32V o)) (hr : assoc "InventoryHoldoutRepliesPercent" q.params = .some (u32V r))
    (ht : assoc "InventoryHoldoutRetweetsPercent" q.params = .some (u32V t)) :
    runFilter (inventoryCtx fm bucket) Src.inventoryHoldoutFilter q cs = .some (keeps (inventoryKept bucket q.user_id o r t) cs) := by
  have m := fun n s => min_100 fm n s
  have lim : ∀ n : Nat, min n 100 < 2 ^ 64 := fun n => Nat.lt_of_le_of_lt (Nat.min_le_right n 100) (by decide)
  simp only [runFilter]
  simp [inventoryCtx, rust, Src.inventoryHoldoutFilter, ho, hr, ht, m]
  rw [partition_eq fm cs (inventoryKept bucket q.user_id o r t)]
  · simp [rust]
  · intro c _
    cases a : c.retweeted_tweet_id <;> cases b : c.in_reply_to_tweet_id <;>
      simp [rust, kind_eq, kind, a, b, held_eq _ _ _ _ _ (lim _), inventoryKept, share, original]

/-- **Taken for an original post.** Without a repost ID and a parent ID, the setting for original posts counts. So if a lookup lost the ID of a repost, the post gets the wrong
setting, and the number comes from its own ID. -/
theorem no_ids_original (bucket : Nat → Nat → Nat) (viewer o r t : Nat) (c : Cand F) (h : c.retweeted_tweet_id = .none) (h' : c.in_reply_to_tweet_id = .none) :
    inventoryKept bucket viewer o r t c = !decide (bucket c.tweet_id viewer < min o 100) := by
  simp [inventoryKept, share, original, h, h']

end FilterMissing
