import OuterFilterProof.Laws

/-!
The functions that `ad_adjacent_served_filter.rs` calls, run from their texts.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} (R : Reads X) (n k : Nat)

abbrev ids (ns : List Nat) : Val X := .list (ns.map fun (m : Nat) => .int m)
abbrev feed (xs : List (FeedItem X)) : Val X := .list (xs.map .item)
def adV : Option (X × Ad) → Val X | some (x, a) => .some (.ad x a) | none => .none
def postV : Option Entry.Post → Val X | some p => .some (.post p) | none => .none

theorem run_isAd (i : FeedItem X) : (linked file R k (n+1)).own "is_ad" [.item i] = .ok (.bool (isAd R i)) (.item i) := by
  rw [own_text R n k "is_ad" Src.isAd rfl]
  unfold Src.isAd isAd adOf
  crunch [linked_reads]
  cases i.item with
  | other x => cases h : R.ad x <;> crunch [h, Option.isSome_some, Option.isSome_none]
  | _ => crunch [Option.isSome_none]

theorem run_asAd (i : FeedItem X) : (linked file R k (n+1)).own "as_ad" [.item i] = .ok (adV (adOf R i)) (.item i) := by
  rw [own_text R n k "as_ad" Src.asAd rfl]
  unfold Src.asAd adOf
  crunch [linked_reads]
  cases i.item with
  | other x => cases h : R.ad x <;> crunch [h, adV]
  | _ => crunch [adV]

theorem run_asPost (i : FeedItem X) : (linked file R k (n+1)).own "as_post" [.item i] = .ok (postV (postOf i)) (.item i) := by
  rw [own_text R n k "as_post" Src.asPost rfl]
  unfold Src.asPost postOf
  crunch [linked_reads]
  cases i.item <;> crunch [postV]

theorem run_postTweetId (i : FeedItem X) : (linked file R k (n+2)).own "post_tweet_id" [.item i] =
    .ok (opt ((postOf i).map fun p => .int p.tweetId)) (.item i) := by
  rw [own_text R (n+1) k "post_tweet_id" Src.postTweetId rfl]
  unfold Src.postTweetId
  crunch [linked_reads, run_asPost]
  cases postOf i <;> crunch [postV]

def sideV : Side → Val X | .above => .tag "Side::Above" | .below => .tag "Side::Below"

theorem run_eligible (x : X) (a : Ad) (p : Entry.Post) (served : List Nat) : (linked file R k (n+1)).own "is_eligible_neighbour" [.ad x a, .post p, ids served] =
    .ok (.bool (eligible R served x p)) (.ad x a) := by
  rw [own_text R n k "is_eligible_neighbour" Src.isEligibleNeighbour rfl]
  unfold Src.isEligibleNeighbour eligible
  crunch [linked_reads, has_ints]
  cases served.contains p.tweetId <;> crunch [linked_reads]
  cases R.avoid p <;> crunch [linked_reads]
  cases R.refuses "should_drop_bsr_low" x p <;> crunch [linked_reads]
  cases R.refuses "should_drop_handle" x p <;> crunch [linked_reads]

theorem run_near (xs : List (FeedItem X)) (i : Nat) (h : i < xs.length) : (linked file R k (n+2)).own "is_ad_neighbour" [feed xs, .int i] =
    .ok (.bool (nextToAd R xs i)) (feed xs) := by
  rw [own_text R (n+1) k "is_ad_neighbour" Src.isAdNeighbour rfl]
  unfold Src.isAdNeighbour nextToAd before
  by_cases i1 : 1 ≤ i
  · have e : xs[i-1]? = some xs[i-1] := List.getElem?_eq_getElem (by omega)
    crunch [linked_reads, i1, e, run_isAd]
    cases isAd R xs[i-1] <;> cases xs[i+1]? <;> crunch [run_isAd]
  · crunch [linked_reads, i1, run_isAd]
    cases xs[i+1]? <;> crunch [run_isAd]

/-- One round of the loop of `first_served_adjacency`. -/
theorem first_round (xs : List (FeedItem X)) (served : List Nat) (y : FeedItem X) (i : Nat) (h : xs[i]? = some y) (body : Rs)
    (hb : body = match Src.firstServedAdjacency with | .fn _ _ _ (.blk (.cons (.forE _ _ b) _)) => b | _ => .nil) :
    inBlock (do bindTo R (.tup (.cons (.var "i") (.cons (.var "item") .nil))) (.tup [.int i, .item y]); let _ ← eval (linked file R k (n+2)) body; pure ())
      { env := [("items", feed xs), ("served", ids served)] } =
    if isAd R y then
      if (before xs i).any (isServed served) then .ret (.some (.tup [.int i, sideV .above])) { env := [("items", feed xs), ("served", ids served)] }
      else if xs[i+1]?.any (isServed served) then .ret (.some (.tup [.int i, sideV .below])) { env := [("items", feed xs), ("served", ids served)] }
      else .ok () { env := [("items", feed xs), ("served", ids served)] }
    else .cont { env := [("items", feed xs), ("served", ids served)] } := by
  subst hb
  unfold Src.firstServedAdjacency before isServed
  have lt := (List.getElem?_eq_some_iff.1 h).1
  crunch [linked_reads, run_isAd]
  cases isAd R y <;> crunch []
  have above : ¬ 1 ≤ i ∨ ∃ z, 1 ≤ i ∧ xs[i-1]? = some z := by
    by_cases h : 1 ≤ i
    · exact .inr ⟨xs[i-1]'(by omega), h, List.getElem?_eq_getElem (by omega)⟩
    · exact .inl h
  have below : xs[i+1]? = none ∨ (∃ z, xs[i+1]? = some z ∧ postOf z = none) ∨ ∃ z p, xs[i+1]? = some z ∧ postOf z = some p := by
    rcases xs[i+1]? with _ | z
    · exact .inl rfl
    · rcases h : postOf z with _ | p
      · exact .inr (.inl ⟨z, rfl, h⟩)
      · exact .inr (.inr ⟨z, p, rfl, h⟩)
  rcases above with i1 | ⟨w, i1, e⟩
  · rcases below with hz | ⟨z, hz, hp⟩ | ⟨z, p, hz, hp⟩
    · crunch [i1, hz, sideV]
    · crunch [i1, hz, hp, run_postTweetId, sideV]
    · cases hs : served.contains p.tweetId <;> crunch [i1, hz, hp, hs, run_postTweetId, has_ints, sideV]
  · rcases hq : postOf w with _ | p'
    · rcases below with hz | ⟨z, hz, hp⟩ | ⟨z, p, hz, hp⟩
      · crunch [i1, e, hq, hz, run_postTweetId, sideV]
      · crunch [i1, e, hq, hz, hp, run_postTweetId, sideV]
      · cases hs : served.contains p.tweetId <;> crunch [i1, e, hq, hz, hp, hs, run_postTweetId, has_ints, sideV]
    · cases ht : served.contains p'.tweetId
      · rcases below with hz | ⟨z, hz, hp⟩ | ⟨z, p, hz, hp⟩
        · crunch [i1, e, hq, ht, hz, run_postTweetId, has_ints, sideV]
        · crunch [i1, e, hq, ht, hz, hp, run_postTweetId, has_ints, sideV]
        · cases hs : served.contains p.tweetId <;> crunch [i1, e, hq, ht, hz, hp, hs, run_postTweetId, has_ints, sideV]
      · crunch [i1, e, hq, ht, run_postTweetId, has_ints, sideV]

/-- The function of the loop in `first_served_adjacency`. -/
theorem first_loop (xs : List (FeedItem X)) (served : List Nat) (f : Val X → M X Unit) (s : St X)
    (one : ∀ i y, xs[i]? = some y → inBlock (f (.tup [.int (i : Nat), .item y])) s =
      if isAd R y then
        if (before xs i).any (isServed served) then .ret (.some (.tup [.int i, sideV .above])) s
        else if xs[i+1]?.any (isServed served) then .ret (.some (.tup [.int i, sideV .below])) s else .ok () s
      else .cont s) (ys : List (FeedItem X)) (i : Nat) (at_ : ∀ j, ys[j]? = xs[i+j]?) :
    loop f (((ys.map .item).zipIdx i).map fun x => .tup [.int (x.2 : Nat), x.1]) s = match firstFrom R served xs ys i with
      | some (i, side) => .ret (.some (.tup [.int i, sideV side])) s
      | none => .ok () s := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih =>
    have next := ih (i+1) fun j => by rw [← List.getElem?_cons_succ (a := y), at_ (j+1)]; congr 1; omega
    rw [List.map_cons, List.zipIdx_cons, List.map_cons, loop]
    simp only [one i y (at_ 0).symm, firstFrom]
    cases isAd R y
    · exact next
    · cases (before xs i).any (isServed served)
      · cases xs[i+1]?.any (isServed served)
        · exact next
        · rfl
      · rfl

def foundV : Option (Nat × Side) → Val X | some (i, side) => .some (.tup [.int i, sideV side]) | none => .none

theorem run_first (xs : List (FeedItem X)) (served : List Nat) : (linked file R k (n+3)).own "first_served_adjacency" [feed xs, ids served] =
    .ok (foundV (firstFrom R served xs xs 0)) (feed xs) := by
  rw [own_text R (n+2) k "first_served_adjacency" Src.firstServedAdjacency rfl]
  rw [call_body rfl]
  have search := first_loop R xs served
    (fun a => do
      bindTo R (.tup (.cons (.var "i") (.cons (.var "item") .nil))) a
      let _ ← eval (linked file R k (n+2)) (match Src.firstServedAdjacency with | .fn _ _ _ (.blk (.cons (.forE _ _ b) _)) => b | _ => .nil)
      pure ()) { env := [("items", feed xs), ("served", ids served)] } (fun i y h => first_round R n k xs served y i h _ rfl) xs 0 fun j => by rw [Nat.zero_add]
  unfold Src.firstServedAdjacency at search ⊢
  simp only [fnBody, fnParams, fnParams.go, List.zip_cons_cons, List.zip_nil_right] at search ⊢
  rw [seq_more, bind_run, eval_items rfl, linked_reads, bind_run]
  unfold pairs
  rw [search]
  rcases firstFrom R served xs xs 0 with _ | ⟨i, side⟩ <;> crunch [foundV, back_]

theorem order_lt {len i : Nat} {side : Side} {c : Nat} (h : i < len) (m : c ∈ order len i side) : c < len ∧ (c + 1 < i ∨ i + 1 < c) := by
  cases side <;> simp only [order, List.mem_append, List.mem_reverse, List.mem_range'_1] at m <;> omega

theorem to_left (i : Nat) (h : 2 ≤ i) : upTo (X := X) 0 ((i : Int) - 2 + 1) = ids (List.range' 0 (i-1)) := by
  unfold upTo; rw [show ((i : Int) - 2 + 1).toNat - (0 : Int).toNat = i - 1 by omega]; rfl
theorem to_right (i len : Nat) : upTo (X := X) ((i : Int) + 2) len = ids (List.range' (i+2) (len - (i+2))) := by
  unfold upTo; rw [show ((i : Int) + 2).toNat = i + 2 by omega, Int.toNat_natCast]
theorem has_two (i : Nat) : (2 ≤ (i : Int)) = (2 ≤ i) := by rw [eq_iff_iff]; omega

theorem run_find (xs : List (FeedItem X)) (served : List Nat) (i : Nat) (side : Side) (h : i < xs.length) :
    (linked file R k (n+3)).own "find_swap_in_candidate" [feed xs, .int i, sideV side, ids served] =
    .ok (opt ((findSwap R served xs i side).map fun (c : Nat) => .int c)) (feed xs) := by
  rw [own_text R (n+2) k "find_swap_in_candidate" Src.findSwapInCandidate rfl]
  unfold Src.findSwapInCandidate findSwap
  have e : xs[i]? = some xs[i] := List.getElem?_eq_getElem h
  crunch [linked_reads, e, run_asAd]
  rcases adOf R xs[i] with _ | ⟨x, a⟩
  · crunch [adV]
  · have inside (c : Nat) (m : c ∈ order xs.length i side) : c < xs.length := (order_lt h m).1
    by_cases two : 2 ≤ i
    · cases side <;>
        crunch [linked_reads, adV, has_two, two, to_left, to_right, sideV, List.length_map, ← List.map_reverse, ← List.map_append] <;>
        rw [first_run (p := movable R served xs x)] <;> try (intro c m; have lt := inside c m; have e : xs[c]? = some xs[c] := List.getElem?_eq_getElem lt)
      · rfl
      · unfold movable
        crunch [linked_reads, run_near R (n+0) k xs c lt, e]
        cases nextToAd R xs c <;> crunch [linked_reads, e, run_asPost]
        rcases postOf xs[c] with _ | p <;> crunch [postV, run_eligible]
      · rfl
      · unfold movable
        crunch [linked_reads, run_near R (n+0) k xs c lt, e]
        cases nextToAd R xs c <;> crunch [linked_reads, e, run_asPost]
        rcases postOf xs[c] with _ | p <;> crunch [postV, run_eligible]
    · have l : order xs.length i side = List.range' (i+2) (xs.length - (i+2)) := by
        cases side <;> simp only [order, show i - 1 = 0 by omega, List.range'_zero, List.reverse_nil, List.nil_append, List.append_nil]
      rw [l] at inside ⊢
      cases side <;>
        crunch [linked_reads, adV, has_two, two, to_left, to_right, sideV, List.length_map] <;>
        rw [first_run (p := movable R served xs x)] <;> try (intro c m; have lt := inside c m; have e : xs[c]? = some xs[c] := List.getElem?_eq_getElem lt)
      · rfl
      · unfold movable
        crunch [linked_reads, run_near R (n+0) k xs c lt, e]
        cases nextToAd R xs c <;> crunch [linked_reads, e, run_asPost]
        rcases postOf xs[c] with _ | p <;> crunch [postV, run_eligible]
      · rfl
      · unfold movable
        crunch [linked_reads, run_near R (n+0) k xs c lt, e]
        cases nextToAd R xs c <;> crunch [linked_reads, e, run_asPost]
        rcases postOf xs[c] with _ | p <;> crunch [postV, run_eligible]

theorem has_lt (c i : Nat) : ((c : Int) < i) = (c < i) := by rw [eq_iff_iff]; omega
theorem has_le (c i : Nat) : ((c : Int) ≤ i) = (c ≤ i) := by rw [eq_iff_iff]; omega

theorem run_insert (xs : List (FeedItem X)) (i c : Nat) (side : Side) (h : c < xs.length) (h' : target i c side < xs.length) :
    (linked file R k (n+1)).own "insert_eligible_neighbour" [feed xs, .int i, sideV side, .int c] = .ok .unit (feed (moved xs i side c)) := by
  rw [own_text R n k "insert_eligible_neighbour" Src.insertEligibleNeighbour rfl]
  unfold Src.insertEligibleNeighbour moved
  have e : xs[c]? = some xs[c] := List.getElem?_eq_getElem h
  have fits : target i c side ≤ (xs.eraseIdx c).length := by rw [List.length_eraseIdx, ite_eq_left h]; omega
  by_cases l : c < i
  · have one : 1 ≤ i := by omega
    cases side <;> simp only [target, l, ite_true] at fits <;>
      crunch [linked_reads, e, target, l, sideV, has_lt, one, map_erase, List.length_map, fits, map_insert]
  · cases side <;> simp only [target, l, ite_false] at fits <;>
      crunch [linked_reads, e, target, l, sideV, has_lt, map_erase, List.length_map, fits, map_insert]

end OuterFilter
