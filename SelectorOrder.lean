import SelectorProof.Large
import SelectorProof.Legacy
import MachineBridge

/-!
# The order that `Selector::sort` returns

`candidate-pipeline/selector.rs` sorts candidates by score in two ways. Large structures in lists of
64 or more are ranked by an unstable sort of (score, position) pairs and then moved by swapping along
cycles. Everything else goes through `sort_by`. The kernel parses that function from its exact text
and the theorems below are about running it.

* `sort_source`: with no NaN score, both ways return the same list, `descending`.
* `sort_positions`: the same in terms of input positions, which decide every tie.
* `descending_stable`, `stable_unique`: that list is the stable descending sort, and the only one.
* `comparator_total_iff`: when the comparator is an order at all if some scores are NaN.
* `nan_ties`, `nan_keeps`, `nan_any_order`: what is left of the guarantee with a NaN score.
* `select_source`, `passthrough_source`: `Selector::select` run with the sort above.
* `f64_laws`, `score_nan`, `demo_selected`: the same on binary64, up to the parsed value model.

Rust is given meaning by `Bridge/Semantics.lean` and `SelectorProof/Context.lean`. Those are
definitions. `notes/SelectorOrder.md` lists what they assume.
-/
namespace SelectorOrder
open Bridge SelectorProof
variable {F C : Type} {L : Link F} {enc : C → Val F} {score : C → F} (s : Env F)

/-! ## 1. No NaN -/

/-- `descending` is a permutation of the input, highest score first, with ties in input order. -/
theorem descending_stable {fm : FloatModel F} (H : FloatLaws fm) (score : C → F) (cs : List C)
    (hn : ∀ c ∈ cs, fm.nan (score c) = false) :
    IsStableSort (desc fm score) cs (descending fm score cs) := by
  have t := mergeSort_stable cs (safe_trans H score) (safe_total H score)
  rw [← descending_safe hn] at t
  have m : ∀ c ∈ descending fm score cs, fm.nan (score c) = false := fun c h => hn c (t.perm.mem_iff.mp h)
  have nn : ∀ x y, fm.le x y = true → fm.nan x = false ∧ fm.nan y = false := by
    intro x y h
    constructor
    · cases hx : fm.nan x with
      | false => rfl
      | true => rw [(H.nan x y hx).1] at h; cases h
    · cases hy : fm.nan y with
      | false => rfl
      | true => rw [(H.nan y x hy).2] at h; cases h
  refine ⟨t.perm, ?_, fun c => ?_⟩
  · refine t.ordered.imp_of_mem fun {a b} ha hb h => ?_
    simpa [safe, m a ha, m b hb] using h
  · cases hc : fm.nan (score c) with
    | false =>
      have e : ∀ l : List C, (∀ x ∈ l, fm.nan (score x) = false) →
          l.filter (fun a => desc fm score a c && desc fm score c a) =
            l.filter fun a => safe fm score a c && safe fm score c a :=
        fun l hl => List.filter_congr fun x hx => by simp [safe, hc, hl x hx]
      rw [e _ m, e _ hn]
      exact t.ties c
    | true =>
      have e : ∀ l : List C, l.filter (fun a => desc fm score a c && desc fm score c a) = [] :=
        fun l => List.filter_eq_nil_iff.mpr fun x _ => by simp [desc, (H.nan _ (score x) hc).1]
      rw [e, e]

/-- No other list has those three properties. -/
theorem stable_unique {fm : FloatModel F} (H : FloatLaws fm) (score : C → F) (cs out : List C)
    (hn : ∀ c ∈ cs, fm.nan (score c) = false) (h : IsStableSort (desc fm score) cs out) :
    out = descending fm score cs :=
  h.unique (fun a ha => (H.total _ _ (hn a ha) (hn a ha)).elim id id) (descending_stable H score cs hn)

/-- `sort_by`, given its documented contract. -/
theorem sort_small (H : FloatLaws L.fm) (hS : StableSort L.stable) (hC : Scored L enc score)
    (cs : List C) (hn : ∀ c ∈ cs, L.fm.nan (score c) = false) (small : L.size < 256 ∨ cs.length < 64) :
    L.sort [.val me, .val (.list (cs.map enc))] s =
      .ok (.list ((descending L.fm score cs).map enc)) s := by
  obtain ⟨cmp, h, r⟩ := legacy_branch s cs hC (small.imp_right .inl)
  have t : totalOn cmp (cs.map enc) = true := by
    rw [totalOn_of enc cmp _ h fun a b => scoreOrd_swap _ _ _]
    intro a ha b hb d hd
    rw [scoreOrd_desc H (hn a ha) (hn b hb), scoreOrd_desc H (hn b hb) (hn d hd),
      scoreOrd_desc H (hn a ha) (hn d hd)]
    exact fun h1 h2 => H.trans _ _ _ h2 h1
  have e := hS.sorts _ _ t
  rw [map_mergeSort_of enc cmp _ h,
    mergeSort_same _ (desc L.fm score) cs fun a ha b hb => scoreOrd_desc H (hn a ha) (hn b hb)] at e
  rcases r with ⟨us, h1, h2⟩ | ⟨h1, _⟩
  · rw [e] at h1
    rw [h2, ← Option.some.inj h1]; rfl
  · rw [e] at h1; cases h1

/-- The unstable sort and the cycle swaps, given the documented contract of `sort_unstable_by`. The
`while` loop never runs more than once per candidate, plus the test that ends it. -/
theorem sort_large (H : FloatLaws L.fm) (hU : UnstableSort L.unstable) (hC : Scored L enc score)
    (cs : List C) (hn : ∀ c ∈ cs, L.fm.nan (score c) = false) (h1 : 256 ≤ L.size)
    (h2 : 64 ≤ cs.length) (hf : cs.length < L.fuel) :
    L.sort [.val me, .val (.list (cs.map enc))] s =
      .ok (.list ((descending L.fm score cs).map enc)) s :=
  large_branch s cs h1 h2 hC H hU hn hf

/-- **The parsed `Selector::sort` is the stable descending sort**, for any size of candidate, any
number of them, any score method without NaN and any library sorts that keep their contracts. -/
theorem sort_source (H : FloatLaws L.fm) (hS : StableSort L.stable) (hU : UnstableSort L.unstable)
    (hC : Scored L enc score) (cs : List C) (hn : ∀ c ∈ cs, L.fm.nan (score c) = false)
    (hf : cs.length < L.fuel) :
    L.sort [.val me, .val (.list (cs.map enc))] s =
        .ok (.list ((descending L.fm score cs).map enc)) s ∧
      IsStableSort (desc L.fm score) cs (descending L.fm score cs) := by
  refine ⟨?_, descending_stable H score cs hn⟩
  by_cases h : L.size < 256 ∨ cs.length < 64
  · exact sort_small s H hS hC cs hn h
  · exact sort_large s H hU hC cs hn (by omega) (by omega) hf

/-- `sort_source` in terms of input positions. The parsed `sort` returns the candidates of a list of
(candidate, input position) that holds each input once. A later one never has a higher score, and if the
scores are equal it had the later position. This also covers candidates that are equal as values. -/
theorem sort_positions (H : FloatLaws L.fm) (hS : StableSort L.stable) (hU : UnstableSort L.unstable)
    (hC : Scored L enc score) (cs : List C) (hn : ∀ c ∈ cs, L.fm.nan (score c) = false)
    (hf : cs.length < L.fuel) :
    ∃ order : List (C × Nat), order.Perm cs.zipIdx ∧
      L.sort [.val me, .val (.list (cs.map enc))] s = .ok (.list ((order.map (·.1)).map enc)) s ∧
      order.Pairwise fun a b => L.fm.le (score b.1) (score a.1) = true ∧
        (L.fm.le (score a.1) (score b.1) = true → a.2 < b.2) := by
  have perm := ranked_perm L.fm score cs
  refine ⟨ranked L.fm score cs, perm, by rw [ranked_fst]; exact (sort_source s H hS hU hC cs hn hf).1, ?_⟩
  have nn : ∀ p ∈ cs.zipIdx, L.fm.nan (score p.1) = false := fun p hp => hn _ (List.fst_mem_of_mem_zipIdx hp)
  have e : ranked L.fm score cs = cs.zipIdx.mergeSort (List.zipIdxLE (safe L.fm score)) :=
    mergeSort_same _ _ _ fun a ha b hb => by simp [List.zipIdxLE, safe, nn a ha, nn b hb]
  have le := List.pairwise_mergeSort (List.zipIdxLE_trans (safe_trans H score))
    (List.zipIdxLE_total (safe_total H score)) cs.zipIdx
  rw [← e] at le
  have ne : (ranked L.fm score cs).Pairwise fun a b => a.2 ≠ b.2 := by
    have : ((ranked L.fm score cs).map (·.2)).Nodup := by
      rw [(perm.map _).nodup_iff]
      simpa using List.nodup_range' (s := 0) (n := cs.length)
    exact List.pairwise_map.mp this
  refine (le.and ne).imp_of_mem fun {a b} ha hb h => ?_
  have na := nn a (perm.mem_iff.mp ha)
  have nb := nn b (perm.mem_iff.mp hb)
  obtain ⟨h, d⟩ := h
  simp only [List.zipIdxLE, safe, desc, na, nb] at h
  cases h1 : L.fm.le (score b.1) (score a.1) <;> cases h2 : L.fm.le (score a.1) (score b.1) <;>
    simp [h1, h2] at h ⊢
  omega

/-- With no ties the scores alone decide: any strictly descending arrangement is the one returned. -/
theorem strict_unique {fm : FloatModel F} (H : FloatLaws fm) (score : C → F) (cs out : List C)
    (hn : ∀ c ∈ cs, fm.nan (score c) = false) (hp : out.Perm cs)
    (h : out.Pairwise fun a b => desc fm score a b = true ∧ desc fm score b a = false) :
    out = descending fm score cs := by
  have t := descending_stable H score cs hn
  refine List.Perm.eq_of_pairwise (le := fun a b => desc fm score a b = true) ?_ (h.imp fun h => h.1)
    t.ordered (hp.trans t.perm.symm)
  intro a b ha hb h1 h2
  have hb := hp.mem_iff.mpr (t.perm.mem_iff.mp hb)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases Nat.lt_trichotomy i j with e | e | e
  · rw [(List.pairwise_iff_getElem.mp h i j hi hj e).2] at h2; cases h2
  · subst e; rfl
  · rw [(List.pairwise_iff_getElem.mp h j i hj hi e).2] at h1; cases h1

/-- `Bridge.sortV`, the evaluator's own `sort_by`, keeps both contracts. So the hypotheses about
library sorts can be met. -/
theorem sortV_contracts : StableSort (sortV (F := F)) ∧ UnstableSort (sortV (F := F)) := by
  have keeps : ∀ (c : Cmp F) l l', sortV c l = .some l' → l'.Perm l := by
    intro c l l' h
    unfold sortV at h
    split at h
    · rw [← Option.some.inj h]; exact List.mergeSort_perm _ _
    · cases h
  refine ⟨⟨fun c l t => by simp [sortV, t], keeps⟩, ⟨fun c l t => ⟨_, by simp only [sortV, t, ite_true]; rfl, ?_⟩, keeps⟩⟩
  simp only [totalOn, Bool.and_eq_true, List.all_eq_true] at t
  obtain ⟨sw, tr⟩ := t
  have e : l.mergeSort (fun a b => c a b != .some .gt) =
      (l.attach.mergeSort fun a b => c a.1 b.1 != .some .gt).map Subtype.val := by
    rw [List.map_mergeSort (s := fun a b => c a b != .some .gt) (fun _ _ _ _ => rfl), List.attach_map_subtype_val]
  rw [e, List.pairwise_map]
  refine List.pairwise_mergeSort (fun a b d h1 h2 => ?_) (fun a b => ?_) _
  · have := tr a.1 a.2 b.1 b.2 d.1 d.2
    revert this
    simp only [h1, h2]
    cases c a.1 d.1 != .some .gt <;> decide
  · have := sw a.1 a.2 b.1 b.2
    simp only [beq_iff_eq] at this
    rw [this.2]
    cases h : c a.1 b.1 with
    | none => rfl
    | some o => cases o <;> rfl

/-! ## 2. A NaN score -/

/-- The comparator `partial_cmp(b, a).unwrap_or(Equal)` is a total order on a list of candidates only
if no score is NaN, or if all the other scores are equal to each other. -/
theorem comparator_total_iff {fm : FloatModel F} (H : FloatLaws fm) (enc : C → Val F) (score : C → F)
    (cmp : Cmp F) (h : ∀ a b, cmp (enc a) (enc b) = .some (scoreOrd fm (score a) (score b)))
    (cs : List C) :
    totalOn cmp (cs.map enc) = true ↔ (∀ c ∈ cs, fm.nan (score c) = false) ∨
      ∀ a ∈ cs, ∀ b ∈ cs, fm.nan (score a) = false → fm.nan (score b) = false →
        fm.le (score a) (score b) = true := by
  rw [totalOn_of enc cmp _ h fun a b => scoreOrd_swap _ _ _]
  constructor
  · intro t
    by_cases hn : ∀ c ∈ cs, fm.nan (score c) = false
    · exact .inl hn
    · right
      intro a ha b hb na nb
      obtain ⟨n, hm, hn⟩ : ∃ n ∈ cs, fm.nan (score n) = true := by
        simpa using hn
      cases hab : fm.le (score a) (score b) with
      | true => rfl
      | false =>
        have hba := (H.total _ _ na nb).resolve_left (by simp [hab])
        have := t b hb n hm a ha
        simp only [scoreOrd_ne_gt, H.nan _ (score b) hn, H.nan _ (score a) hn, hab, hba] at this
        simp at this
  · rintro (hn | tie) a ha b hb d hd
    · rw [scoreOrd_desc H (hn a ha) (hn b hb), scoreOrd_desc H (hn b hb) (hn d hd),
        scoreOrd_desc H (hn a ha) (hn d hd)]
      exact fun h1 h2 => H.trans _ _ _ h2 h1
    · intro _ _
      rw [scoreOrd_ne_gt]
      cases na : fm.nan (score a) with
      | true => simp [H.nan _ (score d) na]
      | false => cases nd : fm.nan (score d) with
        | true => simp [H.nan _ (score a) nd]
        | false => simp [tie d hd a ha nd na]

/-- With a NaN score, and all the other scores equal, `sort` returns its input. -/
theorem nan_ties (H : FloatLaws L.fm) (hS : StableSort L.stable) (hC : Scored L enc score) (cs : List C)
    (hn : ∃ c ∈ cs, L.fm.nan (score c) = true)
    (tie : ∀ a ∈ cs, ∀ b ∈ cs, L.fm.nan (score a) = false → L.fm.nan (score b) = false →
      L.fm.le (score a) (score b) = true) :
    L.sort [.val me, .val (.list (cs.map enc))] s = .ok (.list (cs.map enc)) s := by
  obtain ⟨cmp, h, r⟩ := legacy_branch s cs hC (.inr (.inr hn))
  have e := hS.sorts _ _ ((comparator_total_iff H enc score cmp h cs).mpr (.inr tie))
  rw [map_mergeSort_of enc cmp _ h, List.mergeSort_of_pairwise] at e
  · rcases r with ⟨us, h1, h2⟩ | ⟨h1, _⟩
    · rw [e] at h1
      rw [h2, ← Option.some.inj h1]
    · rw [e] at h1; cases h1
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    rw [scoreOrd_ne_gt]
    cases na : L.fm.nan (score a) with
    | true => simp [H.nan _ (score b) na]
    | false => cases nb : L.fm.nan (score b) with
      | true => simp [H.nan _ (score a) nb]
      | false => simp [tie b hb a ha nb na]

theorem perm_of_map {α β : Type} (f : α → β) {l : List β} {xs : List α} (h : l.Perm (xs.map f)) :
    ∃ ys : List α, ys.Perm xs ∧ l = ys.map f := by
  generalize hm : xs.map f = m at h
  induction h generalizing xs with
  | nil => exact ⟨[], by simp [List.map_eq_nil_iff.mp hm], rfl⟩
  | cons a _ ih =>
    obtain ⟨x, t, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hm
    obtain ⟨ys, p, rfl⟩ := ih rfl
    exact ⟨x :: ys, p.cons x, rfl⟩
  | swap a b _ =>
    obtain ⟨x, t, rfl, rfl, h⟩ := List.map_eq_cons_iff.mp hm
    obtain ⟨y, t, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h
    exact ⟨y :: x :: t, .swap .., rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ys, p, rfl⟩ := ih₂ hm
    obtain ⟨zs, q, rfl⟩ := ih₁ rfl
    exact ⟨zs, q.trans p, rfl⟩

/-- Whatever the scores, the parsed `sort` panics or returns the same candidates in some order. It
drops none, repeats none and is never stuck. -/
theorem nan_keeps (hS : StableSort L.stable) (hC : Scored L enc score) (cs : List C)
    (hn : ∃ c ∈ cs, L.fm.nan (score c) = true) :
    L.sort [.val me, .val (.list (cs.map enc))] s = .panic ∨
      ∃ out : List C, out.Perm cs ∧
        L.sort [.val me, .val (.list (cs.map enc))] s = .ok (.list (out.map enc)) s := by
  obtain ⟨cmp, h, ⟨us, h1, h2⟩ | ⟨_, h2⟩⟩ := legacy_branch s cs hC (.inr (.inr hn))
  · obtain ⟨out, p, rfl⟩ := perm_of_map enc (hS.keeps _ _ _ h1)
    exact .inr ⟨out, p, h2⟩
  · exact .inl h2

/-- `Link` with another `sort_by`. -/
def withSort (L : Link F) (S : SortFn F) : Link F := { L with stable := S }

open Classical in
/-- A `sort_by` that keeps its contract and returns `r` for the list `l` if the comparator is not an
order on it. -/
noncomputable def lawless (l : List (Val F)) (r : Option (List (Val F))) : SortFn F := fun c m =>
  if totalOn c m = true then .some (m.mergeSort fun a b => c a b != .some .gt)
  else if m = l then r else .none

theorem lawless_ok (l : List (Val F)) (r : Option (List (Val F))) (h : ∀ l', r = .some l' → l'.Perm l) :
    StableSort (lawless l r) := by
  constructor
  · intro c m t; simp [lawless, t]
  · intro c m m' e
    unfold lawless at e
    split at e
    · rw [← Option.some.inj e]; exact List.mergeSort_perm _ _
    · split at e
      · rename_i hm; rw [hm]; exact h _ e
      · cases e

/-- **With a NaN score and two different other scores, nothing else is guaranteed.** Every order of
the candidates, and a panic, is the result of the parsed `sort` for some `sort_by` that keeps the
contract. So no statement about order can follow from the source and the documentation of `sort_by`. -/
theorem nan_any_order (H : FloatLaws L.fm) (hC : Scored L enc score) (cs : List C)
    {n a b : C} (hn : n ∈ cs) (ha : a ∈ cs) (hb : b ∈ cs) (nn : L.fm.nan (score n) = true)
    (na : L.fm.nan (score a) = false) (nb : L.fm.nan (score b) = false)
    (lt : L.fm.le (score b) (score a) = false) :
    (∀ out : List C, out.Perm cs → ∃ S, StableSort S ∧
      (withSort L S).sort [.val me, .val (.list (cs.map enc))] s = .ok (.list (out.map enc)) s) ∧
    ∃ S, StableSort S ∧ (withSort L S).sort [.val me, .val (.list (cs.map enc))] s = .panic := by
  have key : ∀ r, ∃ cmp : Cmp F, lawless (cs.map enc) r cmp (cs.map enc) = r ∧
      ((∃ us, r = .some us ∧ (withSort L (lawless (cs.map enc) r)).sort
          [.val me, .val (.list (cs.map enc))] s = .ok (.list us) s) ∨
        r = .none ∧ (withSort L (lawless (cs.map enc) r)).sort
          [.val me, .val (.list (cs.map enc))] s = .panic) := by
    intro r
    have hC' : Scored (withSort L (lawless (cs.map enc) r)) enc score := ⟨hC.value, hC.score⟩
    obtain ⟨cmp, h, o⟩ := legacy_branch s cs hC' (.inr (.inr ⟨n, hn, nn⟩))
    have t : totalOn cmp (cs.map enc) = false := by
      rw [Bool.eq_false_iff]
      intro t
      rcases (comparator_total_iff H enc score cmp h cs).mp t with h | h
      · rw [h n hn] at nn; cases nn
      · rw [h b hb a ha nb na] at lt; cases lt
    have e : lawless (cs.map enc) r cmp (cs.map enc) = r := by simp [lawless, t]
    refine ⟨cmp, e, ?_⟩
    simp only [withSort] at o ⊢
    rw [e] at o
    exact o
  constructor
  · intro out p
    refine ⟨_, lawless_ok (cs.map enc) (.some (out.map enc)) fun l' h => ?_, ?_⟩
    · rw [← Option.some.inj h]; exact p.map enc
    · obtain ⟨_, _, ⟨us, h1, h2⟩ | ⟨h1, _⟩⟩ := key (.some (out.map enc))
      · rw [h2, ← Option.some.inj h1]
      · cases h1
  · refine ⟨_, lawless_ok (cs.map enc) .none fun l' h => (by cases h), ?_⟩
    obtain ⟨_, _, ⟨us, h1, _⟩ | ⟨_, h2⟩⟩ := key .none
    · cases h1
    · exact h2

/-! ## 3. `Selector::select` -/

/-- The parsed `Selector::select`, calling the parsed `sort`. `size` is the implementor's method. -/
def select (L : Link F) (size : Option Nat) : List (Arg F) → Env F → Res F (Val F) :=
  callFn { fm := L.fm, meths := [("sort", false, L.sort), ("size", false, fun _ s => .ok (optV usz size) s)] }
    "Self" Src.selectorSelect

/-- A `SelectResult`. -/
def picked (enc : C → Val F) (selected rest : List C) : Val F :=
  .struct "SelectResult" [("selected", .list (selected.map enc)), ("non_selected", .list (rest.map enc))]

/-- `Bridge.select_source` with the parsed `sort` in place of an assumed order. The first `n` of the
stable descending sort are selected, or all of them if there is no size. -/
theorem select_source (H : FloatLaws L.fm) (hS : StableSort L.stable) (hU : UnstableSort L.unstable)
    (hC : Scored L enc score) (q : Query F) (cs : List C)
    (hn : ∀ c ∈ cs, L.fm.nan (score c) = false) (hf : cs.length < L.fuel) (size : Option Nat) :
    select L size [.val me, .val q.enc, .val (.list (cs.map enc))] s =
      .ok (picked enc ((descending L.fm score cs).take (size.getD cs.length))
        ((descending L.fm score cs).drop (size.getD cs.length))) s := by
  have h := fun s => (sort_source s H hS hU hC cs hn hf).1
  have l : (descending L.fm score cs).length = cs.length := List.length_mergeSort _
  simp only [me] at h
  cases size with
  | none =>
    simp [select, rust, Src.selectorSelect, me, h, picked]
    exact ⟨(List.take_of_length_le (by simp [l])).symm, by omega⟩
  | some n =>
    have h1 : (descending L.fm score cs).take (min n (descending L.fm score cs).length) =
        (descending L.fm score cs).take n := by rw [← List.take_take, List.take_length]
    have h2 : (descending L.fm score cs).drop (min n (descending L.fm score cs).length) =
        (descending L.fm score cs).drop n := by
      by_cases h : n ≤ (descending L.fm score cs).length
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]
    simp [select, rust, Src.selectorSelect, me, h, picked, Nat.min_le_right, ← List.map_take,
      ← List.map_drop, h1, h2]

/-! ## 4. The score that Home Mixer sorts by -/

/-- The parsed `score` of `TopKScoreSelector` and of `PassthroughSelector`, whose text is the same. -/
def scoreMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F) :=
  callFn { fm, consts := [("f64::NEG_INFINITY", .flt fm.negInf)] } "Self" Src.score

/-- A missing score counts as negative infinity. -/
def scoreOf (fm : FloatModel F) (c : Bridge.Cand F) : F := c.score.getD fm.negInf

theorem score_source (L : Link F) (h : L.score = scoreMeth L.fm) : Scored L Cand.enc (scoreOf L.fm) := by
  refine ⟨fun _ => rfl, fun c s => ?_⟩
  rw [h]
  cases e : c.score <;> simp [scoreMeth, rust, Src.score, me, Cand.fields, scoreOf, e, optV]

/-! ## 5. Binary64 -/

/-- Lean's bit-level `f64` satisfies the laws, with infinities and both zeros. -/
theorem f64_laws (pow : Float → Float → Float) : FloatLaws (Machine.f64 pow) := by
  have le_nan : ∀ a b : Float, a.isNaN = true ∨ b.isNaN = true → decide (a ≤ b) = false :=
    fun a b h => decide_eq_false (ForYou.Numerics.nan_unordered h).2
  have ok : ∀ a b : Float, a ≤ b → a.isNaN = false ∧ b.isNaN = false := by
    intro a b h
    constructor
    · exact Bool.eq_false_iff.mpr fun e => (ForYou.Numerics.nan_unordered (.inl e)).2 h
    · exact Bool.eq_false_iff.mpr fun e => (ForYou.Numerics.nan_unordered (.inr e)).2 h
  refine ⟨fun x y h => ⟨le_nan x y (.inl h), le_nan y x (.inr h)⟩, fun x y hx hy => ?_, fun x y z h1 h2 => ?_⟩
  · have := Machine.sortable_float pow [x, y] (by simp; exact ⟨hx, hy⟩)
    exact (this x (by simp) y (by simp) x (by simp)).2.1
  · have ⟨hx, hy⟩ := ok x y (of_decide_eq_true h1)
    have ⟨_, hz⟩ := ok y z (of_decide_eq_true h2)
    have := Machine.sortable_float pow [x, y, z] (by simp; exact ⟨hx, hy, hz⟩)
    exact (this x (by simp) y (by simp) z (by simp)).2.2 h1 h2

/-- A post has a NaN score only if its `score` field holds one. A missing score is not NaN. -/
theorem score_nan (pow : Float → Float → Float) (c : Bridge.Cand Float) :
    (Machine.f64 pow).nan (scoreOf (Machine.f64 pow) c) = true ↔ ∃ x, c.score = .some x ∧ x.isNaN = true := by
  have : (-(1 / 0) : Float).isNaN = false := by decide +kernel
  cases h : c.score <;> simp [scoreOf, h, Machine.f64, this]

/-- A context for binary64 with library sorts `S` and `U`. -/
def link64 (pow : Float → Float → Float) (size fuel : Nat) (S U : SortFn Float) : Link Float where
  fm := Machine.f64 pow
  size := size
  fuel := fuel
  score := scoreMeth (Machine.f64 pow)
  stable := S
  unstable := U

/-- **`PassthroughSelector` on binary64**, which uses the default `select` and has no size: the parsed
`select`, `sort` and `score` keep every post, best score first, if no `score` field is NaN. -/
theorem passthrough_source (pow : Float → Float → Float) (size fuel : Nat) {S U : SortFn Float}
    (hS : StableSort S) (hU : UnstableSort U) (q : Query Float) (cs : List (Bridge.Cand Float))
    (hn : ∀ c ∈ cs, ∀ x, c.score = .some x → x.isNaN = false) (hf : cs.length < fuel) (s : Env Float) :
    select (link64 pow size fuel S U) .none [.val me, .val q.enc, .val (.list (cs.map Cand.enc))] s =
      .ok (picked Cand.enc (descending (Machine.f64 pow) (scoreOf (Machine.f64 pow)) cs) []) s := by
  have h := select_source (L := link64 pow size fuel S U) s (f64_laws pow) hS hU (score_source _ rfl) q cs
    (fun c m => Bool.eq_false_iff.mpr fun e => by
      obtain ⟨x, h1, h2⟩ := (score_nan pow c).mp e
      rw [hn c m x h1] at h2; cases h2) hf .none
  rw [h]
  have l : (descending (Machine.f64 pow) (scoreOf (Machine.f64 pow)) cs).length = cs.length :=
    List.length_mergeSort _
  simp only [link64, Option.getD_none]
  rw [← l, List.take_length, List.drop_length]

/-- A higher score never comes after a lower one in the parsed `sort` on binary64. Equal scores keep
their input order: see `sort_source`. -/
theorem higher_first (pow : Float → Float → Float) (cs : List (Bridge.Cand Float))
    (hn : ∀ c ∈ cs, ∀ x, c.score = .some x → x.isNaN = false) (i j : Nat) (a b : Bridge.Cand Float)
    (ha : (descending (Machine.f64 pow) (scoreOf (Machine.f64 pow)) cs)[i]? = .some a)
    (hb : (descending (Machine.f64 pow) (scoreOf (Machine.f64 pow)) cs)[j]? = .some b)
    (h : scoreOf (Machine.f64 pow) b < scoreOf (Machine.f64 pow) a) : i < j := by
  have p := (descending_stable (f64_laws pow) (scoreOf (Machine.f64 pow)) cs
    (fun c m => Bool.eq_false_iff.mpr fun e => by
      obtain ⟨x, h1, h2⟩ := (score_nan pow c).mp e
      rw [hn c m x h1] at h2; cases h2)).ordered
  have lt := Machine.lt_float (scoreOf (Machine.f64 pow) b) (scoreOf (Machine.f64 pow) a)
  change decide (_ < _) = (decide (_ ≤ _) && !decide (_ ≤ _)) at lt
  rw [decide_eq_true h] at lt
  have ⟨le, lt⟩ := Bool.and_eq_true_iff.mp lt.symm
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact h'
  · subst h'
    rw [le] at lt; cases lt
  · have := List.pairwise_iff_getElem.mp p j i lj li h'
    change decide (_ ≤ _) = true at this
    rw [this] at lt; cases lt

/-- A candidate with an id and a score. -/
def scored (id : Nat) (x : Float) : Bridge.Cand Float := { tweet_id := id, author_id := 0, score := .some x }

/-- **From the parsed value model to the parsed selector.** The parsed `weights_from_params` and
`compute_value_scores` score the four posts of `Machine.demo` on binary64. With those four numbers in
the `score` field, the parsed `select`, `sort` and `score` put the posts in the order of their exact
scores. That the field holds these numbers is an assumption: the code that carries them is not here. -/
theorem demo_selected (mult : List (Arg Float) → Env Float → Res Float (Val Float)) (viewer : Nat) :
    ∃ weights weighted a b c d,
      run (paramCtx (Machine.f64 ForYou.ScoreBounds.modelF.pow)) Src.weightsFromParams
        [.struct "Params" (featureTable (Machine.f64 ForYou.ScoreBounds.modelF.pow) Src.vmParams), u64 viewer] =
          .some weights ∧
      run (scoresFnCtx (Machine.f64 ForYou.ScoreBounds.modelF.pow) mult) Src.computeValueScores
        [weights, plainCtx 0.75, .list (Machine.demo.map (·.2.enc))] =
          .some (Machine.scoresV weighted [a, b, c, d]) ∧
      ∀ (size : Nat) (S U : SortFn Float), StableSort S → UnstableSort U → ∀ (q : Query Float) (s : Env Float),
        select (link64 ForYou.ScoreBounds.modelF.pow size 5 S U) .none
          [.val me, .val q.enc, .val (.list ([scored 0 a, scored 1 b, scored 2 c, scored 3 d].map Cand.enc))] s =
        .ok (picked Cand.enc [scored 2 c, scored 0 a, scored 1 b, scored 3 d] []) s := by
  obtain ⟨w, ws, a, b, c, d, h1, h2, h3, h4, h5⟩ := Machine.demo_final mult viewer
  refine ⟨w, ws, a, b, c, d, h1, h2, fun size S U hS hU q s => ?_⟩
  have num : ∀ x y : Float, x < y → x.isNaN = false ∧ y.isNaN = false := by
    intro x y h
    constructor
    · exact Bool.eq_false_iff.mpr fun e => (ForYou.Numerics.nan_unordered (.inl e)).1 h
    · exact Bool.eq_false_iff.mpr fun e => (ForYou.Numerics.nan_unordered (.inr e)).1 h
  have hn : ∀ p ∈ [scored 0 a, scored 1 b, scored 2 c, scored 3 d], ∀ x, p.score = .some x → x.isNaN = false := by
    simp [scored, num _ _ h3, num _ _ h4, num _ _ h5]
  rw [passthrough_source _ _ _ hS hU q _ hn (by simp)]
  congr 2
  have gt : ∀ x y : Float, y < x → (decide (y ≤ x) = true ∧ decide (x ≤ y) = false) := by
    intro x y h
    have lt := Machine.lt_float y x
    change decide (_ < _) = (decide (_ ≤ _) && !decide (_ ≤ _)) at lt
    rw [decide_eq_true h] at lt
    have ⟨le, lt⟩ := Bool.and_eq_true_iff.mp lt.symm
    exact ⟨le, by simpa using lt⟩
  have tr : ∀ x y z : Float, x < y → y < z → x < z := by
    intro x y z h1 h2
    have ⟨nx, ny⟩ := num _ _ h1
    have nz := (num _ _ h2).2
    rw [(Machine.order_float nx ny).1] at h1
    rw [(Machine.order_float ny nz).1] at h2
    rw [(Machine.order_float nx nz).1]
    grind
  symm
  refine strict_unique (f64_laws _) _ _ _ ?_ ?_ ?_
  · intro p m
    exact Bool.eq_false_iff.mpr fun e => by
      obtain ⟨x, h1, h2⟩ := (score_nan _ p).mp e
      rw [hn p m x h1] at h2; cases h2
  · exact (List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)
  · have ca := gt c a h5
    have cb := gt c b (tr _ _ _ h4 h5)
    have cd := gt c d (tr _ _ _ h3 (tr _ _ _ h4 h5))
    have ab := gt a b h4
    have ad := gt a d (tr _ _ _ h3 h4)
    have bd := gt b d h3
    simp [desc, scoreOf, scored, Machine.f64] at *
    simp [ca, cb, cd, ab, ad, bd]

end SelectorOrder
