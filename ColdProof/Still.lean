import ColdProof.Order

/-! If the clock and the draws do not depend on when they are read, and one place is open, then the run has one result. -/
namespace ColdProof
open Bridge (Val)
variable {F : Type} (W : World F)

theorem mergeSort_congr {β} {r s : β → β → Bool} {l : List β} (h : ∀ a ∈ l, ∀ b ∈ l, r a b = s a b) :
    l.mergeSort r = l.mergeSort s := by
  have := List.map_mergeSort (f := id) (r := r) (s := s) (l := l) h
  simpa using this

theorem eligible_congr {p : Switches F} {langs cs} {xs : List F} {a b : Nat → Option Nat}
    (h : ∀ (i : Nat) c, cs[i]? = some c → a i = b i) : eligible W p langs cs xs a = eligible W p langs cs xs b := by
  unfold eligible
  rw [List.filter_congr fun x hx => by rw [h x.2 x.1 (by simpa [List.mem_zipIdx_iff_getElem?] using hx)]]

theorem pick_congr {p : Switches F} {xs : List F} {e : List Nat} {d d' : Nat → F} (h : ∀ i ∈ e, d i = d' i) :
    pick W p xs d e = pick W p xs d' e := by
  unfold pick
  rw [mergeSort_congr (r := fun i j => byDraw W d i j != .gt) (s := fun i j => byDraw W d' i j != .gt)
    fun a ha b hb => by simp only [byDraw, h a ha, h b hb]]

/-- The ages and draws of a run in which `A` gives the age of a post and `B` the sample. -/
def agesOf (A : Nat → Option Nat) (cs : List (Post F)) (i : Nat) : Option Nat := cs[i]?.bind fun c => A c.tweet_id
def drawsOf (p : Switches F) (cs : List (Post F)) (i : Nat) : F := (cs[i]?.map fun c => reward W p c 0).getD (zero W)

structure Still (A : Nat → Option Nat) (B : F → F → F) : Prop where
  age : ∀ t id, W.age t id = A id
  beta : ∀ t a b, W.beta t a b = B a b

/-- **The one result**, when `lo + 1 = hi`. -/
theorem still_run (h : Laws W) {A B} (st : Still W A B) {p : Switches F} {q : Query F} (tb : Table q.params p) (cs : List (Post F))
    (xs : List F) (hc : cs.length = xs.length) (hf : Counts cs) (tp : q.topic_ids = []) (en : p.enabled = true)
    (one : slotHi p xs.length = slotLo p xs.length + 1) (t : Nat) :
    ∃ t', coldStartFn W [scorer, q.enc, .list (cs.map Post.enc), flts xs] t =
      .ok (Outcome.enc (lifted W p q.understood_languages cs xs (slotLo p xs.length) (agesOf A cs) (drawsOf W p cs))) t' := by
  obtain ⟨o, t', run, s⟩ := cold_start_run W h tb cs xs hc hf t
  rw [ite_eq_left ⟨tp, by simp [opens, en, one]⟩] at s
  obtain ⟨ages, draw, rank, lo, hi, ca, dr, rfl⟩ := s
  have : rank = slotLo p xs.length := by omega
  subst this
  have ea : eligible W p q.understood_languages cs xs ages = eligible W p q.understood_languages cs xs (agesOf A cs) :=
    eligible_congr W fun i c hi => by
      obtain ⟨t, e⟩ := ca i c hi
      simp [agesOf, hi, e, st.age]
  have ed := pick_congr W (p := p) (xs := xs) (d := draw) (d' := drawsOf W p cs)
    (e := eligible W p q.understood_languages cs xs ages) fun i hi => by
      obtain ⟨c, t, ci, e⟩ := dr i hi
      simp only [drawsOf, ci, e, Option.map_some, Option.getD_some, reward, st.beta]
  refine ⟨t', ?_⟩
  rw [run]
  unfold lifted
  rw [ed, ea]
end ColdProof
