import EarlySelectionProof.Posts
import Bridge.Dedup
import AttachProof.Lone

/-!
The parsed `deduplicate` of `drop_duplicates_filter.rs` on the posts that the scorers read, for any key.

The proof is that of `Bridge.dedup_eq`, which is about another encoding of a post. The parsed text (`Bridge.Src.deduplicate`), the map from keys to places
(`Bridge.firstV`, `Bridge.lookup_first`), the loop rule and `FilterResult::partition` are the same ones.
-/
namespace EarlySelectionProof
open Bridge SelectorProof
open FiveProof (Whole)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-- A `FilterResult`. -/
def filterV (r : List (Early F) × List (Early F)) : Val F :=
  .struct "FilterResult" [("kept", .list (r.1.map Early.enc)), ("removed", .list (r.2.map Early.enc))]
@[rust] theorem coerce_filterV (n : String) (as : Rs) (r : List (Early F) × List (Early F)) : coerce (.ty n as) (filterV r) = filterV r := rfl

/-! ## One turn of the loop -/

/-- The sources of post `i` go to the end of those of post `j`. -/
def moved (D : List (Early F)) (j i : Nat) : List (Early F) :=
  match D[j]?, D[i]? with
  | some a, some c => (D.set i (c.give [])).set j (a.give (a.sources ++ c.sources))
  | _, _ => D

/-- Posts, first place of each key, and the flags so far. -/
abbrev Turn (F : Type) := List (Early F) × List (Nat × Nat) × List Bool

def turn (key : Early F → Nat) (t : Turn F) (i : Nat) : Turn F :=
  match t.1[i]? with
  | none => t
  | some c => match t.2.1.find? (·.1 == key c) with
    | some e => (moved t.1 e.2 i, t.2.1, t.2.2 ++ [false])
    | none => (t.1, t.2.1 ++ [(key c, i)], t.2.2 ++ [true])

def turnEnv (s : Env F) (t : Turn F) : Env F :=
  [("keep", .list (t.2.2.map .bool)), ("first", .map (t.2.1.map firstV)), ("key", .closure s), ("candidates", .list (t.1.map Early.enc))]
/-- At the last statement: `partition` reads one flag for each post. -/
def flagsEnv (s : Env F) (t : Turn F) (bs : List Bool) : Env F := ("keep", .list (bs.map .bool)) :: turnEnv s t

/-- What one turn needs: only earlier places in the map, and all in range. -/
def Ready (n : Nat) (t : Turn F) (l : List Nat) : Prop :=
  t.1.length = n ∧ l.Pairwise (· < ·) ∧ (∀ i ∈ l, i < n) ∧ ∀ e ∈ t.2.1, ∀ i ∈ l, e.2 < i

theorem moved_length (D : List (Early F)) (j i : Nat) : (moved D j i).length = D.length := by
  unfold moved; split <;> simp

theorem ready_turn (key : Early F → Nat) (n : Nat) (t : Turn F) (i : Nat) (l : List Nat) (h : Ready n t (i :: l)) : Ready n (turn key t i) l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [List.pairwise_cons] at h2
  have h3' := fun k hk => h3 k (List.mem_cons_of_mem _ hk)
  have h4' := fun e he k hk => h4 e he k (List.mem_cons_of_mem _ hk)
  unfold turn
  split
  · exact ⟨h1, h2.2, h3', h4'⟩
  · split
    · exact ⟨by rw [moved_length]; exact h1, h2.2, h3', h4'⟩
    · refine ⟨h1, h2.2, h3', fun e he k hk => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact h4' e he k hk
      · rw [List.mem_singleton.mp he]; exact h2.1 k hk

theorem turn_lengths (key : Early F → Nat) (l : List Nat) (t : Turn F) (n : Nat) (h : Ready n t l) :
    (l.foldl (turn key) t).1.length = n ∧ (l.foldl (turn key) t).2.2.length = t.2.2.length + l.length := by
  induction l generalizing t with
  | nil => exact ⟨h.1, rfl⟩
  | cons i l ih =>
    have ⟨h1, h2⟩ := ih _ (ready_turn key n t i l h)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, List.length_cons]
    have hi : i < t.1.length := h.1 ▸ h.2.2.1 i (by simp)
    have : (turn key t i).2.2.length = t.2.2.length + 1 := by
      simp only [turn, List.getElem?_eq_getElem hi]
      split <;> simp
    omega

theorem split_flags (f : Fun F) (st : List Bool → Env F) (bs : List Bool) (cs : List (Early F))
    (h : ∀ (c : Early F) b bs, f [c.enc] (st (b :: bs)) = .ok (.bool b) (st bs)) (hl : bs.length = cs.length) :
    splitF f (cs.map Early.enc) (st bs) =
      .ok (((cs.zip bs).filter (·.2)).map fun x => x.1.enc, ((cs.zip bs).filter (!·.2)).map fun x => x.1.enc) (st []) := by
  induction cs generalizing bs with
  | nil => cases bs <;> simp_all [splitF]
  | cons c cs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.map_cons, splitF, h, bind_ok, asBool, ih bs (by simpa using hl)]
      cases b <;> simp

/-! ## The whole function -/

/-- The posts, places and flags after the loop. -/
def turns (key : Early F → Nat) (cs : List (Early F)) : Turn F := (List.range cs.length).foldl (turn key) (cs, [], [])
/-- **What `deduplicate` keeps and removes.** -/
def firsts (key : Early F → Nat) (cs : List (Early F)) : List (Early F) × List (Early F) :=
  ((((turns key cs).1.zip (turns key cs).2.2).filter (·.2)).map (·.1), (((turns key cs).1.zip (turns key cs).2.2).filter (!·.2)).map (·.1))

/-- **The parsed `deduplicate`**, with any closure that gives a number for each post and changes nothing. -/
theorem deduplicate_run (fm : FloatModel F) (key : Early F → Nat) (f : Fun F) (s : Env F) (h : ∀ c, f [c.enc] s = .ok (u64 (key c)) s)
    (cs : List (Early F)) (b : Bool) : dedupFn fm [.val (.list (cs.map Early.enc)), .fn b f] s = .ok (filterV (firsts key cs)) s := by
  have shape : filterV (firsts key cs) = .struct "FilterResult"
      [("kept", .list ((((turns key cs).1.zip (turns key cs).2.2).filter (·.2)).map fun x => x.1.enc)),
       ("removed", .list ((((turns key cs).1.zip (turns key cs).2.2).filter (!·.2)).map fun x => x.1.enc))] := by
    simp only [filterV, firsts, List.map_map]; rfl
  rw [shape]
  unfold turns
  simp [dedupFn, rust, Bridge.Src.deduplicate]
  simp only [show (usz cs.length : Val F) = .int .usize (cs.length : Int) from rfl]
  simp [rust]
  rw [show [("keep", .list []), ("first", .map []), ("key", .closure s), ("candidates", .list (cs.map Early.enc))] = turnEnv s (cs, [], []) from rfl,
    forLoop_inv (st := turnEnv s) (step := turn key) (Inv := Ready cs.length)]
  · rw [show List.range' 0 cs.length = List.range cs.length from List.range_eq_range'.symm]
    have hl := (turn_lengths key (List.range cs.length) (cs, [], []) cs.length ⟨rfl, List.pairwise_lt_range, fun i hi => List.mem_range.mp hi, by simp⟩)
    generalize (List.range cs.length).foldl (turn key) (cs, [], []) = t at hl ⊢
    have hl : t.2.2.length = t.1.length := by rw [hl.1, hl.2]; simp
    simp [rust, turnEnv]
    rw [show [("keep", .list (t.2.2.map .bool)), ("keep", .list (t.2.2.map .bool)), ("first", .map (t.2.1.map firstV)), ("key", .closure s),
        ("candidates", .list (t.1.map Early.enc))] = flagsEnv s t t.2.2 from rfl,
      partition_state fm _ _ false _ (flagsEnv s t []) _ _ (by simp [Early.enc, isRef]) (split_flags _ (flagsEnv s t) t.2.2 t.1 ?_ hl)]
    · simp [rust, flagsEnv, turnEnv]
    · intro c b bs
      simp [rust, flagsEnv, turnEnv]
  · intro t i l hi
    refine ⟨?_, ready_turn key _ t i l hi⟩
    obtain ⟨h1, h2, h3, h4⟩ := hi
    obtain ⟨D, M, K⟩ := t
    have hi := h3 i (by simp)
    simp only at h1 h4
    have hd : i < D.length := h1 ▸ hi
    have hc := List.getElem?_eq_getElem hd
    have hk : keysOk fm (M.map ((fun x => x.1) ∘ firstV)) (u64 (key D[i])) = true := by
      have := keysOk_u64 fm (M.map (·.1)) (key D[i])
      rwa [List.map_map] at this
    have hl := lookup_first fm M (key D[i])
    simp only [turn, hc]
    cases hf : M.find? (·.1 == key D[i]) with
    | none =>
      rw [hf, Option.map_none] at hl
      simp [rust, turnEnv, hc, h, hk, hl, firstV]
    | some e =>
      rw [hf, Option.map_some] at hl
      have he := h4 e (List.mem_of_find?_eq_some hf) i (by simp)
      have hj : e.2 < D.length := Nat.lt_trans he hd
      have hj' := List.getElem?_eq_getElem hj
      have hp : 0 < D.length - i := by omega
      have w0 := fun c : Early F => early_writeP fm c []
      have w1 := fun (c : Early F) as bs => early_writeP fm c (as ++ bs)
      simp only [List.map_nil, List.map_append] at w0 w1
      simp [rust, turnEnv, h, hk, hl, hj, he, hd, Nat.le_of_lt hd, hp, moved, early_readP, w0, w1, Nat.ne_of_gt he]
  · exact List.range_eq_range' ▸ ⟨rfl, List.pairwise_lt_range, fun i hi => List.mem_range.mp hi, by simp⟩

/-! ## Which posts stay -/

theorem moved_bare (D : List (Early F)) (j i : Nat) : (moved D j i).map Early.bare = D.map Early.bare := by
  unfold moved
  split
  · next a c ha hc =>
    refine List.ext_getElem? fun k => ?_
    simp only [List.getElem?_map, List.getElem?_set, List.length_set]
    have hi := (List.getElem?_eq_some_iff.mp hc)
    have hj := (List.getElem?_eq_some_iff.mp ha)
    by_cases h1 : j = k
    · subst h1; obtain ⟨hj, rfl⟩ := hj; simp [hj, bare_give]
    · by_cases h2 : i = k
      · subst h2; obtain ⟨hi, rfl⟩ := hi; simp [h1, hi, bare_give]
      · simp [h1, h2]
  · rfl

/-- The loop changes nothing but the sources, and it sets the flag at the first post of each key. -/
theorem turns_fold (key : Early F → Nat) (key' : Whole F → Nat) (hkey : ∀ c, key' c.bare = key c) (cs : List (Early F)) (m i : Nat) (t : Turn F)
    (hm : i + m = cs.length) (ht : t.1.map Early.bare = cs.map Early.bare) :
    let r := (List.range' i m).foldl (turn key) t
    r.1.map Early.bare = cs.map Early.bare ∧ r.2.2 = t.2.2 ++ firstFlags (t.2.1.map (·.1)) ((cs.map key).drop i) := by
  have hks : ∀ D : List (Early F), D.map key = (D.map Early.bare).map key' := by
    intro D; rw [List.map_map]; exact List.map_congr_left fun c _ => (hkey c).symm
  induction m generalizing i t with
  | zero => simp [ht, show (cs.map key).drop i = [] by simp; omega, firstFlags]
  | succ m ih =>
    have hi : i < cs.length := by omega
    have hk : t.1.map key = cs.map key := by rw [hks, ht, ← hks]
    have hl : t.1.length = cs.length := by simpa using congrArg List.length ht
    have hc := List.getElem?_eq_getElem (hl ▸ hi : i < t.1.length)
    have hd : (cs.map key).drop i = key t.1[i] :: (cs.map key).drop (i + 1) := by
      rw [← hk, List.drop_eq_getElem_cons (by simpa [hl] using hi), List.getElem_map]
    rw [List.range'_succ, List.foldl_cons, hd, firstFlags]
    have hf : (t.2.1.map (·.1)).contains (key t.1[i]) = (t.2.1.find? (·.1 == key t.1[i])).isSome := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.find?_isSome, List.mem_map]
      simp
    rw [hf]
    cases he : t.2.1.find? (·.1 == key t.1[i]) with
    | none =>
      have hs : turn key t i = (t.1, t.2.1 ++ [(key t.1[i], i)], t.2.2 ++ [true]) := by
        simp only [turn, hc, he]
      have := ih (i + 1) (turn key t i) (by omega) (by rw [hs]; exact ht)
      simpa [hs] using this
    | some e =>
      have hs : turn key t i = (moved t.1 e.2 i, t.2.1, t.2.2 ++ [false]) := by
        simp only [turn, hc, he]
      have := ih (i + 1) (turn key t i) (by omega) (by rw [hs, moved_bare]; exact ht)
      simpa [hs] using this

theorem turns_are (key : Early F → Nat) (key' : Whole F → Nat) (hkey : ∀ c, key' c.bare = key c) (cs : List (Early F)) :
    (turns key cs).1.map Early.bare = cs.map Early.bare ∧ (turns key cs).2.2 = firstFlags [] (cs.map key) := by
  have h := turns_fold key key' hkey cs cs.length 0 (cs, [], []) (by omega) rfl
  rw [← List.range_eq_range'] at h
  simpa [turns] using h

theorem picked_sublist {α : Type} : ∀ (xs : List α) (bs : List Bool), (((xs.zip bs).filter (·.2)).map (·.1)).Sublist xs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, true :: bs => by simpa using picked_sublist xs bs
  | x :: xs, false :: bs => by simpa using (picked_sublist xs bs).cons x

theorem picked_map {α β : Type} (g : α → β) (xs : List α) (bs : List Bool) :
    ((xs.zip bs).filter (·.2)).map (fun x => g x.1) = (((xs.map g).zip bs).filter (·.2)).map (·.1) := by
  rw [List.zip_map_left, List.filter_map, List.map_map]; rfl

section
variable (key : Early F → Nat) (key' : Whole F → Nat) (hkey : ∀ c, key' c.bare = key c) (cs : List (Early F))
include hkey

/-- **The kept posts are some of the input, in its order, and equal to it except for their sources.** -/
theorem firsts_came : Came cs (firsts key cs).1 := by
  show (((((turns key cs).1.zip (turns key cs).2.2).filter (·.2)).map (·.1)).map Early.bare).Sublist (cs.map Early.bare)
  rw [← (turns_are key key' hkey cs).1]
  exact List.Sublist.map _ (picked_sublist _ _)

/-- **All their keys are different.** -/
theorem firsts_distinct : ((firsts key cs).1.map key).Nodup := by
  obtain ⟨same, flags⟩ := turns_are key key' hkey cs
  have keys : (turns key cs).1.map key = cs.map key := by
    have h := congrArg (List.map key') same
    rw [List.map_map, List.map_map] at h
    exact (List.map_congr_left fun c _ => (hkey c).symm).trans (h.trans (List.map_congr_left fun c _ => hkey c))
  have e : (firsts key cs).1.map key = (((cs.map key).zip (firstFlags [] (cs.map key))).filter (·.2)).map (·.1) := by
    refine Eq.trans (List.map_map (l := ((turns key cs).1.zip (turns key cs).2.2).filter (·.2)) (f := (·.1)) (g := key)) ?_
    refine (picked_map key (turns key cs).1 (turns key cs).2.2).trans ?_
    rw [keys, flags]
  rw [e]
  exact (AttachProof.firstFlags_distinct (cs.map key) []).1
end

/-! ## When nothing is removed, and when something is -/

theorem flags_all : ∀ (ks seen : List Nat), ks.Nodup → (∀ k ∈ ks, k ∉ seen) → firstFlags seen ks = List.replicate ks.length true
  | [], _, _, _ => rfl
  | k :: ks, seen, n, new => by
    have c : seen.contains k = false := by simpa using new k (by simp)
    rw [List.nodup_cons] at n
    have rest := flags_all ks (seen ++ [k]) n.2 (by
      intro x m y
      rcases List.mem_append.mp y with y | y
      · exact new x (by simp [m]) y
      · rw [List.mem_singleton.mp y] at m; exact n.1 m)
    simp only [firstFlags, c, Bool.not_false, Bool.false_eq_true, ite_false, rest, List.length_cons, List.replicate_succ]

theorem picked_all {α : Type} : ∀ xs : List α, (((xs.zip (List.replicate xs.length true)).filter (·.2)).map (·.1)) = xs ∧
    (((xs.zip (List.replicate xs.length true)).filter (!·.2)).map (·.1)) = []
  | [] => ⟨rfl, rfl⟩
  | x :: xs => by
    have h := picked_all xs
    exact ⟨congrArg (x :: ·) h.1, h.2⟩

section
variable (key : Early F → Nat) (key' : Whole F → Nat) (hkey : ∀ c, key' c.bare = key c) (cs : List (Early F))
include hkey

/-- **If all keys are different, every post stays** and nothing is removed. -/
theorem firsts_all (n : (cs.map key).Nodup) : (firsts key cs).1.map Early.bare = cs.map Early.bare ∧ (firsts key cs).2 = [] := by
  obtain ⟨same, flags⟩ := turns_are key key' hkey cs
  have len : (turns key cs).1.length = cs.length := by simpa using congrArg List.length same
  rw [flags_all (cs.map key) [] n (by simp), List.length_map, ← len] at flags
  have h := picked_all (turns key cs).1
  rw [← flags] at h
  exact ⟨(congrArg (List.map Early.bare) h.1).trans same, h.2⟩

/-- **If two keys are equal, fewer posts stay.** -/
theorem firsts_fewer (n : ¬(cs.map key).Nodup) : (firsts key cs).1.length < cs.length := by
  have c := firsts_came key key' hkey cs
  have le : (firsts key cs).1.length ≤ cs.length := by simpa using List.Sublist.length_le c
  refine Nat.lt_of_le_of_ne le fun e => n ?_
  have same := List.Sublist.eq_of_length c (by simpa using e)
  have keys := congrArg (List.map key') same
  rw [List.map_map, List.map_map] at keys
  have keys : (firsts key cs).1.map key = cs.map key :=
    (List.map_congr_left fun c _ => (hkey c).symm).trans (keys.trans (List.map_congr_left fun c _ => hkey c))
  rw [← keys]
  exact firsts_distinct key key' hkey cs
end
end EarlySelectionProof
