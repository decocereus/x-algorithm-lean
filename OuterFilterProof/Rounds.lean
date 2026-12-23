import OuterFilterProof.Helpers

/-!
The main loop of `AdAdjacentServedFilter::filter`: one round of the text is `round`, and all rounds are `settle`.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

/-! ## The first ad next to a served post -/

theorem served_post {served : List Nat} {j : FeedItem X} (h : isServed served j = true) : ∃ p, postOf j = some p ∧ served.contains p.tweetId = true := by
  unfold isServed at h
  rcases e : postOf j with _ | p
  · rw [e] at h; cases h
  · rw [e] at h; exact ⟨p, rfl, h⟩

/-- An ad at `i`, and a served post on that side of it. -/
def Hot (R : Reads X) (served : List Nat) (xs : List (FeedItem X)) (i : Nat) (side : Side) : Prop :=
  ∃ a w, xs[i]? = some a ∧ isAd R a = true ∧ isServed served w = true ∧ match side with | .above => 1 ≤ i ∧ xs[i-1]? = some w | .below => xs[i+1]? = some w

theorem firstFrom_hot (R : Reads X) (served : List Nat) (xs ys : List (FeedItem X)) (n : Nat) (at_ : ∀ j, ys[j]? = xs[n+j]?) {i : Nat} {side : Side}
    (h : firstFrom R served xs ys n = some (i, side)) : Hot R served xs i side := by
  induction ys generalizing n with
  | nil => cases h
  | cons y ys ih =>
    have next := ih (n+1) fun j => by rw [← List.getElem?_cons_succ (a := y), at_ (j+1)]; congr 1; omega
    have here := (at_ 0).symm
    rw [List.getElem?_cons_zero, Nat.add_zero] at here
    unfold firstFrom at h
    split at h
    · next ad =>
      split at h
      · next hot =>
        cases h
        obtain ⟨w, hw, sw⟩ := (Option.any_eq_true _ _).1 hot
        unfold before at hw
        split at hw
        · next one => exact ⟨y, w, here, ad, sw, one, hw⟩
        · cases hw
      · split at h
        · next hot =>
          cases h
          obtain ⟨w, hw, sw⟩ := (Option.any_eq_true _ _).1 hot
          exact ⟨y, w, here, ad, sw, hw⟩
        · exact next h
    · exact next h

theorem first_hot (R : Reads X) (served : List Nat) (xs : List (FeedItem X)) {i : Nat} {side : Side} (h : firstFrom R served xs xs 0 = some (i, side)) :
    Hot R served xs i side := firstFrom_hot R served xs xs 0 (fun j => by rw [Nat.zero_add]) h

/-- What `findSwap` finds: an eligible post that is no neighbour of any ad. -/
theorem findSwap_some {R : Reads X} {served : List Nat} {xs : List (FeedItem X)} {i c : Nat} {side : Side} (lt : i < xs.length)
    (h : findSwap R served xs i side = some c) : c < xs.length ∧ (c + 1 < i ∨ i + 1 < c) ∧ nextToAd R xs c = false ∧
      ∃ y p x a, xs[c]? = some y ∧ postOf y = some p ∧ xs[i]?.bind (adOf R) = some (x, a) ∧ eligible R served x p = true := by
  unfold findSwap at h
  rcases e : xs[i]?.bind (adOf R) with _ | ⟨x, a⟩
  · rw [e] at h; cases h
  · rw [e, Option.bind_some] at h
    have m := order_lt lt (List.mem_of_find?_eq_some h)
    have ok := List.find?_some h
    unfold movable at ok
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨p, hp, el⟩ := (Option.any_eq_true _ _).1 ok.2
    obtain ⟨y, hy, hp⟩ := Option.bind_eq_some_iff.1 hp
    exact ⟨m.1, m.2, ok.1, y, p, x, a, hy, hp, rfl, el⟩

theorem target_lt {xs : List (FeedItem X)} {R : Reads X} {served : List Nat} {i c : Nat} {side : Side} (hot : Hot R served xs i side)
    (lt : c < xs.length) (far : c + 1 < i ∨ i + 1 < c) : target i c side < xs.length := by
  obtain ⟨_, _, h, _, _, _⟩ := hot
  have := (List.getElem?_eq_some_iff.1 h).1
  cases side <;> simp only [target] <;> split <;> omega

/-! ## The statements -/

def stmts : Rs → Nat → Rs
  | r, 0 => r
  | .cons _ r, n+1 => stmts r n
  | _, _ => .nil
def body : Rs := fnBody Src.adjacent
def stmt (n : Nat) : Rs := match stmts body n with | .cons e _ => e | _ => .nil

/-- The variables that `filter` has set before its loop and does not change after. -/
structure Fixed (X : Type) where
  total : Int
  unserved : Val X
  seen : Val X
  served : List Nat
  q : Query X
  cs : List (FeedItem X)

/-- The variables that the loop changes. -/
structure Vars (X : Type) where
  acted : List Int := []
  swaps : Nat := 0
  drops : List (Val X) := []
  removed : List (FeedItem X) := []
  items : List (FeedItem X)

abbrev ints_ (ns : List Int) : Val X := .list (ns.map .int)

/-- `drops` counts the dropped ads. It is fixed once the loop is over. -/
abbrev at_ (F : Fixed X) (V : Vars X) (d : Nat) : St X :=
  { env := [("acted_ad_ids", ints_ V.acted), ("drop_count", .int d), ("insert_count", .int V.swaps), ("drops", .list V.drops), ("removed", feed V.removed),
      ("items", feed V.items), ("total_ads", .int F.total), ("unserved_posts", F.unserved), ("served_posts", F.seen), ("served", ids F.served),
      ("self", .unit), ("query", .query F.q), ("candidates", feed F.cs)] }

theorem insert_int (ns : List Int) (n : Int) : ∃ (ms : List Int) (b : Bool),
    (if hasInt (X := X) n (ns.map .int) = true then (.list (ns.map .int), .bool false) else (.list (ns.map .int ++ [.int n]), .bool true) : Val X × Val X) =
    (ints_ ms, .bool b) := by
  cases hasInt (X := X) n (ns.map Val.int)
  · exact ⟨ns ++ [n], true, by rw [ints_, List.map_append]; rfl⟩
  · exact ⟨ns, false, rfl⟩

theorem feed_add (a : List (FeedItem X)) (y : FeedItem X) : Val.list (a.map .item ++ [.item y]) = feed (a ++ [y]) := by
  unfold feed; rw [List.map_append]; rfl

/-- The `while` of the text, one round. -/
def roundOf (W : World X) : M X Bool := match stmt 13 with
  | .call _ (.cons c b) => inBlock do if ← truth (← eval W c) then do let _ ← args W b; pure true else pure false
  | _ => stuck

theorem round_text (R : Reads X) (n : Nat) (F : Fixed X) (V : Vars X) :
    ∃ acted drops, roundOf (linked file R n 3) (at_ F V V.removed.length) = match round R F.served V.items with
      | none => .ok false (at_ F V V.removed.length)
      | some r => .ok true (at_ F { acted, drops, swaps := V.swaps + (if r.swapped then 1 else 0), removed := V.removed ++ r.dropped, items := r.items }
          (V.removed ++ r.dropped).length) := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  unfold roundOf round
  rcases e : firstFrom R F.served xs xs 0 with _ | ⟨i, side⟩
  · refine ⟨[], [], ?_⟩
    simp only [stmt, stmts, body, fnBody, Src.adjacent]
    crunch [run_first R 0, e, foundV]
  · have hot := first_hot R F.served xs e
    obtain ⟨y, w, hy, ad, sw, near⟩ := hot
    have lt := (List.getElem?_eq_some_iff.1 hy).1
    obtain ⟨⟨x, a⟩, hx⟩ := Option.isSome_iff_exists.1 ad
    obtain ⟨p, hp, _⟩ := served_post sw
    obtain ⟨acted', b, ins⟩ := insert_int (X := X) acted a.postId
    rcases f : findSwap R F.served xs i side with _ | c
    · refine ⟨acted', drops ++ [.app "blocked_ad" [.ad x a, .tag "AdDropReason::ServedNeighbour", .int p.tweetId]], ?_⟩
      simp only [stmt, stmts, body, fnBody, Src.adjacent]
      have rf := run_find R 0 n xs F.served i side lt
      rw [f] at rf
      cases side
      · obtain ⟨i1, hw⟩ := near
        simp only [sideV, Option.map_none, opt] at rf
        crunch [linked_reads, run_first R 0, e, foundV, sideV, hy, hw, hx, hp, i1, run_asAd, run_asPost, adV, postV, ins, rf, map_erase]
        simp only [f, feed_add, Option.toList, List.length_append, Bool.false_eq_true, ite_false]
        rfl
      · simp only [sideV, Option.map_none, opt] at rf
        crunch [linked_reads, run_first R 0, e, foundV, sideV, hy, near, hx, hp, run_asAd, run_asPost, adV, postV, ins, rf, map_erase]
        simp only [f, feed_add, Option.toList, List.length_append, Bool.false_eq_true, ite_false]
        rfl
    · refine ⟨acted', drops, ?_⟩
      have hc := findSwap_some lt f
      have ht := target_lt ⟨y, w, hy, ad, sw, near⟩ hc.1 hc.2.1
      simp only [stmt, stmts, body, fnBody, Src.adjacent]
      crunch [linked_reads, run_first R 0, e, f, foundV, hy, hx, run_asAd, adV, ins, run_find R 0 n xs F.served i side lt, run_insert R 2 n xs i c side hc.1 ht]
      rfl

/-! ## All rounds -/

/-- At most `n` rounds of the text, from any state of the loop. -/
theorem rounds_text (R : Reads X) (m : Nat) (F : Fixed X) (n : Nat) (V : Vars X) :
    match settle R F.served n V.items with
    | none => whileLoop (roundOf (linked file R m 3)) n (at_ F V V.removed.length) = .tired
    | some r => ∃ acted drops swaps, (0 < swaps ↔ 0 < V.swaps ∨ r.swapped = true) ∧ whileLoop (roundOf (linked file R m 3)) n (at_ F V V.removed.length) =
        .ok .unit (at_ F { acted, drops, swaps, removed := V.removed ++ r.dropped, items := r.items } (V.removed ++ r.dropped).length) := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    obtain ⟨acted, drops, one⟩ := round_text R m F V
    unfold settle
    rcases e : round R F.served V.items with _ | r
    · rw [e] at one
      refine ⟨V.acted, V.drops, V.swaps, by simp only [Bool.false_eq_true, or_false], ?_⟩
      unfold whileLoop
      rw [one]
      simp only [List.append_nil]
    · rw [e] at one
      have next := ih { acted, drops, swaps := V.swaps + (if r.swapped then 1 else 0), removed := V.removed ++ r.dropped, items := r.items }
      simp only at next ⊢
      rcases e' : settle R F.served n r.items with _ | r'
      · rw [e'] at next
        simp only [Option.map_none]
        unfold whileLoop
        rw [one]
        exact next
      · rw [e'] at next
        obtain ⟨acted', drops', swaps', more, run⟩ := next
        refine ⟨acted', drops', swaps', ?_, ?_⟩
        · rw [more]
          cases r.swapped <;> simp <;> omega
        · unfold whileLoop
          rw [one]
          simp only [← List.append_assoc]
          exact run

/-! ## The ends -/

/-- Take ads off the end. -/
def popRound (W : World X) : M X Bool := match stmt 14 with
  | .ite _ (.blk (.cons (.call _ (.cons c b)) _)) _ => inBlock do if ← truth (← eval W c) then do let _ ← args W b; pure true else pure false
  | _ => stuck
/-- Take ads off the start. -/
def shiftRound (W : World X) : M X Bool := match stmt 14 with
  | .ite _ (.blk (.cons _ (.cons (.call _ (.cons c b)) _))) _ => inBlock do if ← truth (← eval W c) then do let _ ← args W b; pure true else pure false
  | _ => stuck

theorem pop_text (R : Reads X) (n : Nat) (F : Fixed X) (V : Vars X) (d : Nat) : popRound (linked file R n 3) (at_ F V d) = match V.items.getLast? with
    | some y => if isAd R y then .ok true (at_ F { V with items := V.items.dropLast, removed := V.removed ++ [y] } d) else .ok false (at_ F V d)
    | none => .ok false (at_ F V d) := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  simp only [popRound, stmt, stmts, body, fnBody, Src.adjacent]
  rcases e : xs.getLast? with _ | y
  · crunch [List.getLast?_map, e]
  · cases a : isAd R y <;> crunch [List.getLast?_map, e, a, run_isAd, ← List.map_dropLast]
    simp only [feed_add]

theorem shift_text (R : Reads X) (n : Nat) (F : Fixed X) (V : Vars X) (d : Nat) : shiftRound (linked file R n 3) (at_ F V d) = match V.items with
    | y :: ys => if isAd R y then .ok true (at_ F { V with items := ys, removed := V.removed ++ [y] } d) else .ok false (at_ F V d)
    | [] => .ok false (at_ F V d) := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  simp only [shiftRound, stmt, stmts, body, fnBody, Src.adjacent]
  cases xs with
  | nil => crunch [List.map_nil, List.head?_nil]
  | cons y ys =>
    cases a : isAd R y <;> crunch [List.map_cons, List.head?_cons, a, run_isAd, Int.toNat_zero, List.getElem?_cons_zero, List.eraseIdx_cons_zero]
    simp only [feed_add]

theorem shift_all (R : Reads X) (m : Nat) (F : Fixed X) (d n : Nat) (V : Vars X) : whileLoop (shiftRound (linked file R m 3)) n (at_ F V d) =
    if (V.items.takeWhile (isAd R)).length < n then
      .ok .unit (at_ F { V with items := V.items.dropWhile (isAd R), removed := V.removed ++ V.items.takeWhile (isAd R) } d)
    else .tired := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  induction n generalizing xs removed with
  | zero => rfl
  | succ n ih =>
    unfold whileLoop
    rw [shift_text]
    cases xs with
    | nil => simp only [List.takeWhile_nil, List.dropWhile_nil, List.append_nil, List.length_nil, Nat.zero_lt_succ, ite_true]
    | cons y ys =>
      cases a : isAd R y
      · simp only [a, Bool.false_eq_true, ite_false, List.takeWhile_cons, List.dropWhile_cons, List.append_nil, List.length_nil, Nat.zero_lt_succ, ite_true]
      · simp only [a, ite_true, List.takeWhile_cons, List.dropWhile_cons, List.length_cons, Nat.succ_lt_succ_iff, ih, List.append_assoc, List.cons_append, List.nil_append]

theorem pop_all (R : Reads X) (m : Nat) (F : Fixed X) (d n : Nat) (V : Vars X) : whileLoop (popRound (linked file R m 3)) n (at_ F V d) =
    if (V.items.reverse.takeWhile (isAd R)).length < n then
      .ok .unit (at_ F { V with items := (V.items.reverse.dropWhile (isAd R)).reverse, removed := V.removed ++ V.items.reverse.takeWhile (isAd R) } d)
    else .tired := by
  obtain ⟨acted, swaps, drops, removed, xs⟩ := V
  obtain ⟨zs, rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse, (List.reverse_reverse xs).symm⟩
  simp only [List.reverse_reverse]
  induction n generalizing zs removed with
  | zero => rfl
  | succ n ih =>
    unfold whileLoop
    rw [pop_text]
    cases zs with
    | nil => simp only [List.reverse_nil, List.getLast?_nil, List.takeWhile_nil, List.dropWhile_nil, List.append_nil, List.length_nil, Nat.zero_lt_succ, ite_true]
    | cons y ys =>
      simp only [List.getLast?_reverse, List.head?_cons, List.dropLast_reverse, List.tail_cons]
      cases a : isAd R y
      · simp only [a, Bool.false_eq_true, ite_false, List.takeWhile_cons, List.dropWhile_cons, List.append_nil, List.length_nil, Nat.zero_lt_succ, ite_true]
      · simp only [a, ite_true, List.takeWhile_cons, List.dropWhile_cons, List.length_cons, Nat.succ_lt_succ_iff, ih, List.append_assoc, List.cons_append, List.nil_append]

end OuterFilter
