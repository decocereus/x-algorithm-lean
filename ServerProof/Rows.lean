import ServerProof.Cards

/-! The two loops of `add_cards` that place the cards, run from their text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}
namespace Services
variable (S : Services X K)
section
variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X))

/-! ### Placing the cards -/

/-- Put a payload on a post. -/
def attachTo (payload : String) (i : FeedItem X) : FeedItem X :=
  match i.item with
  | .post p => { i with item := .post { p with supplementaryFrame := some (Entry.cardFrame Entry.headsRoute payload 0) } }
  | _ => i

def attachAt (items : List (FeedItem X)) (c : Nat × String) : List (FeedItem X) := items.modify c.1 (attachTo c.2)

/-- Statement 19, the branch for frames on posts. -/
def attachStmts : Rs := match back 19 cardStmts with | .cons (.ite _ (.blk b) _) _ => b | _ => .nil

/-- The variables at the last loops. -/
def lateEnv (mid : Env X) (items : List (FeedItem X)) : Env X := mid ++ [("items", itemsV items)]

theorem set_item (items : List (FeedItem X)) (k : Nat) (f : FeedItem X → FeedItem X) (i : FeedItem X) (h : items[k]? = some i) :
    (items.map itemV).set k (itemV (f i)) = (items.modify k f).map itemV := by
  induction items generalizing k with
  | nil => simp at h
  | cons a as ih => cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h; simp [ih k h]

theorem lookup_late (mid : Env X) (items : List (FeedItem X)) (h : lookup "items" mid = .none) :
    lookup "items" (lateEnv mid items) = .some (itemsV items) := by
  induction mid with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨y, v⟩ := a
    by_cases e : y = "items"
    · simp [lookup, e] at h
    · simp only [lookup, e, ite_false] at h
      simp only [lateEnv, List.cons_append, lookup, e, ite_false]
      exact ih h

theorem replace_late (mid : Env X) (items new : List (FeedItem X)) (h : lookup "items" mid = .none) :
    replace "items" (itemsV new) (lateEnv mid items) = .some (lateEnv mid new) := by
  induction mid with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨y, v⟩ := a
    by_cases e : y = "items"
    · simp [lookup, e] at h
    · simp only [lookup, e, ite_false] at h
      simp only [lateEnv, List.cons_append, replace, e, ite_false]
      rw [show as ++ [("items", itemsV items)] = lateEnv as items from rfl, ih h]
      rfl

theorem lookup_other (mid : Env X) (items : List (FeedItem X)) (h : lookup "card_frame" mid = .none) :
    lookup "card_frame" (lateEnv mid items) = .none := by
  induction mid with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨y, v⟩ := a
    by_cases e : y = "card_frame"
    · simp [lookup, e] at h
    · simp only [lookup, e, ite_false] at h
      simp only [lateEnv, List.cons_append, lookup, e, ite_false]
      exact ih h

theorem late_length (mid : Env X) (items : List (FeedItem X)) : (lateEnv mid items).length = mid.length + 1 := by
  simp [lateEnv]

theorem attach_turn (mid : Env X) (items : List (FeedItem X)) (h : lookup "items" mid = .none)
    (free : lookup "card_frame" mid = .none) (c : Nat × String)
    (len : c.1 < items.length) :
    turn (S.world (n + 1)) deep (loopPat attachStmts 0) (loopBody attachStmts 0) (pairV c) (lateEnv mid items) =
      pure (lateEnv mid (attachAt items c)) := by
  obtain ⟨k, payload⟩ := c
  obtain ⟨⟨pos, i⟩, at_⟩ : ∃ i, items[k]? = some i := ⟨_, List.getElem?_eq_getElem len⟩
  have card := (S.reach_text n .unit "card_frame" [.str payload, .nat 0] Src.cardFrame rfl).trans (S.card_frame_source n payload 0)
  have at' : (items.map itemV)[k]? = some (itemV ⟨pos, i⟩) := by simp [at_]
  have put := set_item items k (attachTo payload) _ at_
  have new := replace_late mid items (attachAt items (k, payload)) h
  simp only [itemsV] at new
  have old := lookup_late mid items h
  simp only [itemsV] at old
  cases i with
  | post p =>
    simp only [attachTo, itemV, innerV, Entry.cardFrame] at put
    runs [turn, loopPat, loopBody, attachStmts, cardStmts, back, Src.addCards, pairV, placeOf, old, readAt, at', itemV, innerV,
      lookup_other mid items free, late_length, pureCall, card, writeAt, frameV, asFrame, Entry.cardFrame, put]
    rw [show items.modify k (attachTo payload) = attachAt items (k, payload) from rfl, new]
    runs [late_length]
    pops
  | _ =>
    runs [turn, loopPat, loopBody, attachStmts, cardStmts, back, Src.addCards, pairV, placeOf, old, readAt, at', itemV, innerV, late_length]
    have same : attachAt items (k, payload) = items := by
      apply List.ext_getElem?
      intro m
      by_cases e : k = m
      · subst e; simp [attachAt, at_, attachTo]
      · simp [attachAt, e]
    rw [same]
    pops

structure Rows (X : Type) where
  rows : List (FeedItem X) := []
  cards : List (Nat × String)
  occurrence : Nat := 0

/-- The last loop: an item, and its card in a row below it. -/
def layRow (s : Rows X) (b : FeedItem X × Nat) : Rows X :=
  match s.cards with
  | c :: cs => if c.1 = b.2 then
      { rows := s.rows ++ [b.1, { position := b.1.position, item := .frame (Entry.cardFrame Entry.headsRoute c.2 s.occurrence) }]
        cards := cs, occurrence := s.occurrence + 1 }
    else { s with rows := s.rows ++ [b.1] }
  | [] => { s with rows := s.rows ++ [b.1] }

def rowEnv (rest : Env X) (s : Rows X) : Env X :=
  ("occurrence", .nat s.occurrence) :: ("cards", .list (s.cards.map pairV)) :: ("rows", itemsV s.rows) :: rest

theorem row_turn (rest : Env X) (free : lookup "card_frame" rest = .none) (b : FeedItem X × Nat) (s : Rows X) :
    turn (S.world (n + 1)) deep (loopPat cardStmts 23) (loopBody cardStmts 23) (indexedV b) (rowEnv rest s) =
      pure (rowEnv rest (layRow s b)) := by
  obtain ⟨⟨pos, i⟩, k⟩ := b
  obtain ⟨rows, cards, occ⟩ := s
  cases cards with
  | nil =>
    runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, indexedV, rowEnv, layRow, itemsV, List.map_nil, List.map_append, List.map_cons]
    pops
  | cons c cs =>
    obtain ⟨j, payload⟩ := c
    have card := (S.reach_text n .unit "card_frame" [.str payload, .nat occ] Src.cardFrame rfl).trans (S.card_frame_source n payload occ)
    by_cases h : j = k
    · runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, indexedV, rowEnv, layRow, itemsV, List.map_nil, List.map_append, List.map_cons, pairV, h,
        beq_self_eq_true, pureCall, free, card, innerV, change, itemV]
      pops
    · have h' : (j == k) = false := by simpa using h
      runs [turn, loopPat, loopBody, cardStmts, back, Src.addCards, indexedV, rowEnv, layRow, itemsV, List.map_nil, List.map_append, List.map_cons, pairV, h, h']
      pops

end
end Services
end ServerProof
