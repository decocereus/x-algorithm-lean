import ServerProof.Feed

/-!
What `add_cards` can do to a list of items. The folds of `Services.placed` become two recursive functions, and `Carded`
says what they keep.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-! ## Outcomes -/

theorem ok_bind {E R α β : Type} {m : M E R α} {f : α → M E R β} {h t : List E} {b : β} :
    (m >>= f) h = .ok b t ↔ ∃ a t1 t2, m h = .ok a t1 ∧ f a (h ++ t1) = .ok b t2 ∧ t = t1 ++ t2 := by
  simp only [bind_def, M.bind]
  cases e : m h with
  | ok a t1 =>
    simp only
    constructor
    · intro k
      cases e' : f a (h ++ t1) <;> rw [e'] at k <;> simp [Out.after] at k
      exact ⟨a, t1, _, rfl, by rw [e', k.1], k.2.symm⟩
    · rintro ⟨a', t1', t2, e1, e2, rfl⟩
      cases e1
      rw [e2]; rfl
  | _ => simp

theorem ok_pure {E R α : Type} {a b : α} {h t : List E} : (pure a : M E R α) h = .ok b t ↔ a = b ∧ t = [] := by
  simp only [pure_def, Out.ok.injEq]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩

theorem ok_observed {α β : Type} {c : Call X} {f : α → β} {g : History X K → α} {h t : History X K} {b : β} :
    observed c f g h = .ok b t ↔ b = f (g (h ++ [.call c])) ∧ t = [.call c] := by
  simp only [observed, record, Out.after, Out.ok.injEq]
  exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩

/-! ## The two placements, by index -/

/-- The payload for item `k`. -/
def payloadAt (cards : List (Nat × String)) (k : Nat) : Option String := (cards.find? (·.1 == k)).map (·.2)

/-- The row for a card. It takes the position of its post. -/
def cardRow (x : FeedItem X) (payload : String) (occurrence : Nat) : FeedItem X :=
  { position := x.position, item := .frame (Entry.cardFrame Entry.headsRoute payload occurrence) }

def attachFrom (card : Nat → Option String) (k : Nat) : List (FeedItem X) → List (FeedItem X)
  | [] => []
  | x :: xs => (match card k with | some s => Services.attachTo s x | none => x) :: attachFrom card (k + 1) xs

def insertFrom (card : Nat → Option String) (k occurrence : Nat) : List (FeedItem X) → List (FeedItem X)
  | [] => []
  | x :: xs => match card k with
    | some s => x :: cardRow x s occurrence :: insertFrom card (k + 1) (occurrence + 1) xs
    | none => x :: insertFrom card (k + 1) occurrence xs

abbrev Ascends (cards : List (Nat × String)) : Prop := cards.Pairwise fun a b => a.1 < b.1

theorem attachFrom_get (card : Nat → Option String) (xs : List (FeedItem X)) (k i : Nat) :
    (attachFrom card k xs)[i]? = xs[i]?.map fun x => match card (k + i) with | some s => Services.attachTo s x | none => x := by
  induction xs generalizing k i with
  | nil => simp [attachFrom]
  | cons x xs ih => cases i with
    | zero => simp [attachFrom]
    | succ i => simp [attachFrom, ih, Nat.add_right_comm, Nat.add_assoc]

theorem payload_absent {cards : List (Nat × String)} {k : Nat} (h : ∀ c ∈ cards, c.1 ≠ k) : payloadAt cards k = none := by
  simpa [payloadAt, List.find?_eq_none] using h

theorem attach_get (cards : List (Nat × String)) (up : Ascends cards) (xs : List (FeedItem X)) (i : Nat) :
    (cards.foldl Services.attachAt xs)[i]? =
      xs[i]?.map fun x => match payloadAt cards i with | some s => Services.attachTo s x | none => x := by
  induction cards generalizing xs with
  | nil => simp [payloadAt]
  | cons c cs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp up
    rw [List.foldl_cons, ih rest]
    by_cases e : c.1 = i
    · have : payloadAt cs i = none := payload_absent fun c' m => by have := first c' m; omega
      have here : payloadAt (c :: cs) i = some c.2 := by simp [payloadAt, e]
      simp [this, here, Services.attachAt, e]
      rfl
    · have : payloadAt (c :: cs) i = payloadAt cs i := by simp [payloadAt, e]
      simp [this, Services.attachAt, e]

theorem attach_eq (cards : List (Nat × String)) (up : Ascends cards) (xs : List (FeedItem X)) :
    cards.foldl Services.attachAt xs = attachFrom (payloadAt cards) 0 xs := by
  apply List.ext_getElem?
  intro i
  rw [attach_get cards up, attachFrom_get, Nat.zero_add]

theorem insertFrom_congr {f g : Nat → Option String} (xs : List (FeedItem X)) (k occ : Nat) (h : ∀ i, k ≤ i → f i = g i) :
    insertFrom f k occ xs = insertFrom g k occ xs := by
  induction xs generalizing k occ with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertFrom, h k (Nat.le_refl k)]
    have next (occ : Nat) := ih (k + 1) occ fun i hi => h i (by omega)
    cases g k <;> simp only [next]

theorem rows_eq (xs : List (FeedItem X)) (rows : List (FeedItem X)) (cards : List (Nat × String)) (k occ : Nat) (up : Ascends cards)
    (low : ∀ c ∈ cards, k ≤ c.1) :
    ((xs.zipIdx k).foldl Services.layRow ⟨rows, cards, occ⟩).rows = rows ++ insertFrom (payloadAt cards) k occ xs := by
  induction xs generalizing rows cards k occ with
  | nil => simp [insertFrom]
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldl_cons]
    cases cards with
    | nil =>
      simp only [Services.layRow]
      rw [ih _ _ _ _ .nil (by simp)]
      simp [insertFrom, payloadAt]
    | cons c cs =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp up
      by_cases e : c.1 = k
      · simp only [Services.layRow, e, ite_true]
        rw [ih _ _ _ _ rest fun c' m => by have := first c' m; omega]
        have here : payloadAt (c :: cs) k = some c.2 := by simp [payloadAt, e]
        simp only [insertFrom, here, cardRow, List.append_assoc, List.cons_append, List.nil_append]
        rw [insertFrom_congr xs (k + 1) (occ + 1) fun i hi => by
          show payloadAt cs i = payloadAt (c :: cs) i
          have : c.1 ≠ i := by omega
          simp [payloadAt, this]]
      · have above : ∀ c' ∈ c :: cs, k + 1 ≤ c'.1 := by
          intro c' m
          have := low c' m
          rcases List.mem_cons.mp m with rfl | m
          · omega
          · have := first c' m; have := low c (by simp); omega
        simp only [Services.layRow, e, ite_false]
        rw [ih _ _ _ _ up above]
        have : payloadAt (c :: cs) k = none := payload_absent fun c' m => by have := above c' m; omega
        simp [insertFrom, this]

theorem bodies_ascend (S : Services X K) (exact supplementary : Bool) (items : List (FeedItem X)) : Ascends (S.bodies exact supplementary items) := by
  unfold Services.bodies
  generalize 0 = k
  suffices H : ∀ k, Ascends ((items.zipIdx k).filterMap fun b => (S.bodyOf exact supplementary b.1).map (b.2, ·)) ∧
      ∀ c ∈ (items.zipIdx k).filterMap fun b => (S.bodyOf exact supplementary b.1).map (b.2, ·), k ≤ c.1 from (H k).1
  induction items with
  | nil => simp [Ascends]
  | cons x xs ih =>
    intro k
    obtain ⟨up, low⟩ := ih (k + 1)
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases S.bodyOf exact supplementary x with
    | none => exact ⟨up, fun c m => by have := low c m; omega⟩
    | some b =>
      refine ⟨List.pairwise_cons.mpr ⟨fun c m => by have := low c m; simp only; omega, up⟩, fun c m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_refl _
      · have := low c m; omega

theorem arrived_ascend {bs : List (Nat × String)} (up : Ascends bs) (rs : List Reply) : Ascends (Services.arrived bs rs) := by
  induction bs generalizing rs with
  | nil => simp [Services.arrived, Ascends]
  | cons b bs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp up
    cases rs with
    | nil => simp [Services.arrived, Ascends]
    | cons r rs =>
      have tail := ih rest rs
      simp only [Services.arrived, List.zip_cons_cons, List.filterMap_cons] at tail ⊢
      cases r.payload? with
      | none => exact tail
      | some p =>
        refine List.pairwise_cons.mpr ⟨fun c m => ?_, tail⟩
        simp only [List.mem_filterMap, Option.map_eq_some_iff] at m
        obtain ⟨a, ha, _, _, rfl⟩ := m
        exact first a.1 (List.of_mem_zip ha).1

/-- **Where the cards go**, by index. -/
theorem placed_eq (S : Services X K) (exact supplementary : Bool) (items : List (FeedItem X)) (rs : List Reply) :
    let card := payloadAt (Services.arrived (S.bodies exact supplementary items) rs)
    Services.placed supplementary items (Services.arrived (S.bodies exact supplementary items) rs) =
      if supplementary then attachFrom card 0 items else insertFrom card 0 0 items := by
  intro card
  have up := arrived_ascend (bodies_ascend S exact supplementary items) rs
  cases supplementary with
  | true => exact attach_eq _ up _
  | false => simpa [Services.placed] using rows_eq items [] _ 0 0 up (by simp)

/-! ## What stays -/

/-- `ys` is `xs`, in the same order and with nothing lost, plus heads cards. A card is a frame on a post, or a row
directly below a post, with the position of that post. -/
inductive Carded : List (FeedItem X) → List (FeedItem X) → Prop
  | nil : Carded [] []
  | same (x : FeedItem X) {xs ys} : Carded xs ys → Carded (x :: xs) (x :: ys)
  | on (n : Int) (p : Entry.Post) (payload : String) {xs ys} : Carded xs ys →
      Carded (⟨n, .post p⟩ :: xs) (⟨n, .post { p with supplementaryFrame := some (Entry.cardFrame Entry.headsRoute payload 0) }⟩ :: ys)
  | under (n : Int) (p : Entry.Post) (payload : String) (occurrence : Nat) {xs ys} : Carded xs ys →
      Carded (⟨n, .post p⟩ :: xs) (⟨n, .post p⟩ :: ⟨n, .frame (Entry.cardFrame Entry.headsRoute payload occurrence)⟩ :: ys)

theorem Carded.refl : ∀ xs : List (FeedItem X), Carded xs xs
  | [] => .nil
  | x :: xs => .same x (Carded.refl xs)

theorem attach_carded (card : Nat → Option String) (xs : List (FeedItem X)) (k : Nat) : Carded xs (attachFrom card k xs) := by
  induction xs generalizing k with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨n, i⟩ := x
    unfold attachFrom
    cases card k with
    | none => exact .same _ (ih _)
    | some s => cases i with
      | post p => exact .on n p s (ih _)
      | _ => exact .same _ (ih _)

theorem insert_carded (card : Nat → Option String) (xs : List (FeedItem X)) (k occ : Nat)
    (posts : ∀ i x s, xs[i]? = some x → card (k + i) = some s → ∃ p, x.item = .post p) : Carded xs (insertFrom card k occ xs) := by
  induction xs generalizing k occ with
  | nil => exact .nil
  | cons x xs ih =>
    have next : ∀ i x s, xs[i]? = some x → card (k + 1 + i) = some s → ∃ p, x.item = .post p := fun i y s a b =>
      posts (i + 1) y s (by simpa using a) (by rw [← b]; congr 1; omega)
    unfold insertFrom
    cases e : card k with
    | none => exact .same _ (ih _ _ next)
    | some s =>
      obtain ⟨p, h⟩ := posts 0 x s rfl e
      obtain ⟨n, i⟩ := x
      cases h
      exact .under n p s occ (ih _ _ next)

/-- Only a post gets a card. -/
theorem card_post (S : Services X K) {exact supplementary : Bool} {items : List (FeedItem X)} {rs : List Reply} {k : Nat} {s : String}
    {x : FeedItem X} (at_ : items[k]? = some x) (h : payloadAt (Services.arrived (S.bodies exact supplementary items) rs) k = some s) :
    ∃ p, x.item = .post p := by
  simp only [payloadAt, Option.map_eq_some_iff] at h
  obtain ⟨c, found, -⟩ := h
  have key : c.1 = k := by simpa using List.find?_some found
  have m := List.mem_of_find?_eq_some found
  simp only [Services.arrived, List.mem_filterMap, Option.map_eq_some_iff] at m
  obtain ⟨a, ha, _, _, rfl⟩ := m
  have b := (List.of_mem_zip ha).1
  simp only [Services.bodies, List.mem_filterMap, Option.map_eq_some_iff] at b
  obtain ⟨⟨y, j⟩, hy, body, asks, e⟩ := b
  have j' : j = k := by rw [← key, ← e]
  have : items[j]? = some y := by simpa using List.mem_zipIdx_iff_getElem?.mp hy
  rw [j', at_] at this
  cases this
  obtain ⟨n, i⟩ := x
  cases i with
  | post p => exact ⟨p, rfl⟩
  | _ => simp [Services.bodyOf] at asks

theorem placed_carded (S : Services X K) (exact supplementary : Bool) (items : List (FeedItem X)) (rs : List Reply) :
    Carded items (Services.placed supplementary items (Services.arrived (S.bodies exact supplementary items) rs)) := by
  rw [placed_eq]
  cases supplementary with
  | true => exact attach_carded _ _ _
  | false => exact insert_carded _ _ _ _ fun i x s a b => card_post S a (by simpa using b)

end ServerProof
