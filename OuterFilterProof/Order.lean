import OuterFilterProof.Adjacent

/-!
What `adjacent` does to a feed: its rounds come to an end, nothing but ads goes, and posts keep their data.
-/
namespace OuterFilter
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

/-! ## Lists -/

theorem erase_parts {α : Type} (l : List α) (c : Nat) : l.eraseIdx c = l.take c ++ l.drop (c+1) := by
  induction l generalizing c with
  | nil => simp only [List.eraseIdx_nil, List.take_nil, List.drop_nil, List.append_nil]
  | cons a l ih => cases c with
    | zero => rfl
    | succ c => simp only [List.eraseIdx_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih]
theorem insert_parts {α : Type} (l : List α) (t : Nat) (a : α) (h : t ≤ l.length) : l.insertIdx t a = l.take t ++ a :: l.drop t := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih => cases l with
    | nil => cases h
    | cons b l => simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih l (Nat.le_of_succ_le_succ h)]
theorem split_at {α : Type} {l : List α} {c : Nat} {a : α} (h : l[c]? = some a) : l = l.take c ++ a :: l.drop (c+1) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
theorem last_take {α : Type} (l : List α) (t : Nat) (h : t ≤ l.length) : (l.take t).getLast? = if 1 ≤ t then l[t-1]? else none := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left h]
  split
  · rw [List.getElem?_take_of_lt (by omega)]
  · rw [show t = 0 by omega]; rfl
theorem head_drop {α : Type} (l : List α) (t : Nat) : (l.drop t).head? = l[t]? := by
  rw [List.head?_drop]

/-! ## Ads next to served posts -/

section
variable (R : Reads X) (served : List Nat)

def touch (a b : FeedItem X) : Bool := isAd R a && isServed served b || isServed served a && isAd R b

def seam (a b : Option (FeedItem X)) : Nat := match a, b with
  | some a, some b => if touch R served a b then 1 else 0
  | _, _ => 0

/-- How many neighbours are an ad and a served post. -/
def heat : List (FeedItem X) → Nat
  | [] => 0
  | a :: r => seam R served (some a) r.head? + heat r

def ads (xs : List (FeedItem X)) : Nat := (xs.filter (isAd R)).length

theorem seam_le (a b : Option (FeedItem X)) : seam R served a b ≤ 1 := by
  unfold seam; split
  · split <;> omega
  · omega

theorem seam_none (a : Option (FeedItem X)) : seam R served a none = 0 := by cases a <;> rfl
theorem seam_none' (a : Option (FeedItem X)) : seam R served none a = 0 := rfl

theorem heat_append (a b : List (FeedItem X)) : heat R served (a ++ b) = heat R served a + seam R served a.getLast? b.head? + heat R served b := by
  induction a with
  | nil => simp only [List.nil_append, heat, List.getLast?_nil, seam_none', Nat.zero_add]
  | cons x a ih =>
    rw [List.cons_append, heat, ih, heat]
    cases a with
    | nil => simp only [List.nil_append, heat, List.getLast?_nil, List.getLast?_singleton, List.head?_nil, seam_none, seam_none']; omega
    | cons y a => simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega

theorem heat_le (xs : List (FeedItem X)) : heat R served xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => have := seam_le R served (some x) xs.head?; rw [heat, List.length_cons]; omega

theorem post_no_ad {i : FeedItem X} {p : Entry.Post} (h : postOf i = some p) : isAd R i = false := by
  unfold postOf at h; unfold isAd adOf
  split at h <;> simp_all
theorem served_no_ad {i : FeedItem X} (h : isServed served i = true) : isAd R i = false := by
  obtain ⟨p, hp, _⟩ := served_post h; exact post_no_ad R hp

/-- A post that was not served before is next to nothing. -/
theorem touch_new {i : FeedItem X} {p : Entry.Post} (h : postOf i = some p) (n : served.contains p.tweetId = false) (j : FeedItem X) :
    touch R served i j = false ∧ touch R served j i = false := by
  have a := post_no_ad R h
  have s : isServed served i = false := by unfold isServed; rw [h]; exact n
  unfold touch; simp only [a, s, Bool.false_and, Bool.and_false, Bool.or_false, and_self]

theorem seam_new {i : FeedItem X} {p : Entry.Post} (h : postOf i = some p) (n : served.contains p.tweetId = false) (o : Option (FeedItem X)) :
    seam R served (some i) o = 0 ∧ seam R served o (some i) = 0 := by
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some j => obtain ⟨a, b⟩ := touch_new R served h n j; simp only [seam, a, b, Bool.false_eq_true, ite_false, and_self]

theorem seam_noAds (a b : Option (FeedItem X)) (ha : a.any (isAd R) = false) (hb : b.any (isAd R) = false) : seam R served a b = 0 := by
  cases a with
  | none => rfl
  | some a => cases b with
    | none => rfl
    | some b =>
      simp only [Option.any_some] at ha hb
      simp only [seam, touch, ha, hb, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false]

/-! ## One round -/

/-- The feed around the moved post, before and after. -/
theorem moved_heat {xs : List (FeedItem X)} {i c : Nat} {side : Side} (hot : Hot R served xs i side) (f : findSwap R served xs i side = some c) :
    heat R served (moved xs i side c) + 1 = heat R served xs := by
  have lt : i < xs.length := by obtain ⟨_, _, h, _⟩ := hot; exact (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨clt, far, quiet, y, p, x, a, hy, hp, _, el⟩ := findSwap_some lt f
  have tlt := target_lt hot clt far
  have new : served.contains p.tweetId = false := by
    unfold eligible at el
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at el
    exact el.1.1.1.1
  obtain ⟨b, w, hb, ad, sw, near⟩ := hot
  have tle : target i c side ≤ (xs.eraseIdx c).length := by rw [List.length_eraseIdx, ite_eq_left clt]; omega
  unfold moved
  rw [hy]
  simp only
  rw [insert_parts _ _ _ tle, heat_append, heat, List.head?_cons]
  have around : heat R served (xs.eraseIdx c) = heat R served xs := by
    have q : (if 1 ≤ c then xs[c-1]? else none).any (isAd R) = false ∧ xs[c+1]?.any (isAd R) = false := by
      unfold nextToAd before at quiet; exact Bool.or_eq_false_iff.1 quiet
    conv => rhs; rw [split_at hy, heat_append, heat, List.head?_cons]
    rw [erase_parts, heat_append, (seam_new R served hp new _).1, (seam_new R served hp new _).2, last_take _ _ (Nat.le_of_lt clt), head_drop,
      seam_noAds R served _ _ q.1 q.2]
    omega
  have cutHere : heat R served (xs.eraseIdx c) = heat R served ((xs.eraseIdx c).take (target i c side)) + 1 + heat R served ((xs.eraseIdx c).drop (target i c side)) := by
    conv => lhs; rw [← List.take_append_drop (target i c side) (xs.eraseIdx c), heat_append]
    congr 2
    generalize ht : target i c side = t at tle ⊢
    rw [last_take _ _ tle, head_drop]
    have at_ (j : Nat) : (xs.eraseIdx c)[j]? = if j < c then xs[j]? else xs[j+1]? := List.getElem?_eraseIdx ..
    have one : touch R served b w = true ∧ touch R served w b = true := by unfold touch; simp only [ad, sw, Bool.and_self, Bool.or_true, Bool.true_or, and_self]
    cases side with
    | above =>
      obtain ⟨i1, hw⟩ := near
      rcases far with l | l
      · rw [target, ite_eq_left (show c < i by omega)] at ht; subst ht
        rw [ite_eq_left (show 1 ≤ i - 1 by omega), at_, at_, ite_eq_right (by omega), ite_eq_right (by omega),
          show i - 1 - 1 + 1 = i - 1 by omega, show i - 1 + 1 = i by omega, hw, hb]
        simp only [seam, one.2, ite_true]
      · rw [target, ite_eq_right (show ¬ c < i by omega)] at ht; subst ht
        rw [ite_eq_left i1, at_, at_, ite_eq_left (by omega), ite_eq_left (by omega), hw, hb]
        simp only [seam, one.2, ite_true]
    | below =>
      simp only at near
      rcases far with l | l
      · rw [target, ite_eq_left (show c < i by omega)] at ht; subst ht
        rw [ite_eq_left (show 1 ≤ i by omega), at_, at_, ite_eq_right (by omega), ite_eq_right (by omega), show i - 1 + 1 = i by omega, near, hb]
        simp only [seam, one.1, ite_true]
      · rw [target, ite_eq_right (show ¬ c < i by omega)] at ht; subst ht
        rw [ite_eq_left (show 1 ≤ i + 1 by omega), at_, at_, ite_eq_left (by omega), ite_eq_left (by omega), show i + 1 - 1 = i by omega, near, hb]
        simp only [seam, one.1, ite_true]
  rw [(seam_new R served hp new _).1, (seam_new R served hp new _).2]
  omega

theorem dropped_heat {xs : List (FeedItem X)} {i : Nat} {side : Side} (hot : Hot R served xs i side) : heat R served (xs.eraseIdx i) ≤ heat R served xs := by
  obtain ⟨b, w, hb, ad, sw, near⟩ := hot
  have lt := (List.getElem?_eq_some_iff.1 hb).1
  have one : touch R served b w = true ∧ touch R served w b = true := by unfold touch; simp only [ad, sw, Bool.and_self, Bool.or_true, Bool.true_or, and_self]
  conv => rhs; rw [split_at hb, heat_append, heat, List.head?_cons]
  rw [erase_parts, heat_append, last_take _ _ (Nat.le_of_lt lt), head_drop]
  have le := seam_le R served (if 1 ≤ i then xs[i-1]? else none) xs[i+1]?
  cases side with
  | above =>
    obtain ⟨i1, hw⟩ := near
    rw [ite_eq_left i1, hw] at le ⊢
    have : seam R served (some w) (some b) = 1 := by simp only [seam, one.2, ite_true]
    omega
  | below =>
    simp only at near
    rw [near] at le ⊢
    have : seam R served (some b) (some w) = 1 := by simp only [seam, one.1, ite_true]
    omega

/-! ## Nothing is lost -/

theorem erase_perm {α : Type} {l : List α} {c : Nat} {a : α} (h : l[c]? = some a) : (a :: l.eraseIdx c).Perm l := by
  conv => rhs; rw [split_at h]
  rw [erase_parts]; exact List.perm_middle.symm

theorem moved_perm {xs : List (FeedItem X)} {i c : Nat} {side : Side} (h : target i c side ≤ (xs.eraseIdx c).length) : (moved xs i side c).Perm xs := by
  unfold moved
  rcases e : xs[c]? with _ | p
  · exact List.Perm.refl _
  · simp only
    rw [insert_parts _ _ _ h]
    exact (List.perm_middle.trans (by rw [List.take_append_drop])).trans (erase_perm e)

theorem ads_perm {xs ys : List (FeedItem X)} (h : xs.Perm ys) : ads R xs = ads R ys := (h.filter _).length_eq

/-- What one round does: a post moves next to an ad, or an ad goes. -/
inductive Step (xs : List (FeedItem X)) : Settled X → Prop
  | swap (i c : Nat) (side : Side) (hot : Hot R served xs i side) (found : findSwap R served xs i side = some c) : Step xs ⟨moved xs i side c, [], true⟩
  | drop (i : Nat) (side : Side) (a : FeedItem X) (hot : Hot R served xs i side) (none_ : findSwap R served xs i side = none) (at_ : xs[i]? = some a) (ad : isAd R a = true) :
      Step xs ⟨xs.eraseIdx i, [a], false⟩

theorem round_step {xs : List (FeedItem X)} {r : Settled X} (h : round R served xs = some r) : Step R served xs r := by
  unfold round at h
  rcases e : firstFrom R served xs xs 0 with _ | ⟨i, side⟩
  · rw [e] at h; cases h
  · rw [e] at h
    have hot := first_hot R served xs e
    rcases f : findSwap R served xs i side with _ | c
    · obtain ⟨a, w, ha, ad, sw, near⟩ := hot
      simp only [Option.map_some, f, ha, Option.toList] at h
      cases h
      exact .drop i side a ⟨a, w, ha, ad, sw, near⟩ f ha ad
    · simp only [Option.map_some, f] at h
      cases h
      exact .swap i c side hot f

theorem step_perm {xs : List (FeedItem X)} {r : Settled X} (h : Step R served xs r) : (r.items ++ r.dropped).Perm xs := by
  cases h with
  | swap i c side hot f =>
    have lt : i < xs.length := by obtain ⟨_, _, h, _⟩ := hot; exact (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨clt, far, _⟩ := findSwap_some lt f
    have tlt := target_lt hot clt far
    rw [List.append_nil]
    exact moved_perm (by rw [List.length_eraseIdx, ite_eq_left clt]; omega)
  | drop i side a hot n at_ ad => exact List.perm_append_comm.trans (erase_perm at_)

/-- Each round takes away an ad, or a place where an ad touches a served post. -/
theorem step_less {xs : List (FeedItem X)} {r : Settled X} (h : Step R served xs r) :
    heat R served r.items + ads R r.items + 1 ≤ heat R served xs + ads R xs := by
  have p := ads_perm R (step_perm R served h)
  cases h with
  | swap i c side hot f =>
    have := moved_heat R served hot f
    rw [List.append_nil] at p
    simp only at p ⊢
    omega
  | drop i side a hot n at_ ad =>
    have := dropped_heat R served hot
    simp only [ads, List.filter_append, List.length_append, List.filter_cons, ad, ite_true, List.filter_nil, List.length_cons, List.length_nil] at p ⊢
    omega

/-- **The rounds come to an end.** -/
theorem settle_done (n : Nat) (xs : List (FeedItem X)) (h : heat R served xs + ads R xs < n) : ∃ s, settle R served n xs = some s := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    unfold settle
    rcases e : round R served xs with _ | r
    · exact ⟨_, rfl⟩
    · have := step_less R served (round_step R served e)
      obtain ⟨s, hs⟩ := ih r.items (by omega)
      exact ⟨_, by simp only [hs, Option.map_some]; rfl⟩

theorem settle_enough (cs : List (FeedItem X)) : ∃ s, settle R served (enough cs) cs = some s := by
  apply settle_done
  have := heat_le R served cs
  have : ads R cs ≤ cs.length := List.length_filter_le ..
  unfold enough; omega

/-- More rounds change nothing. -/
theorem settle_more {n m : Nat} (le : n ≤ m) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) : settle R served m xs = some s := by
  induction n generalizing m xs s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold settle at h ⊢
    rcases e : round R served xs with _ | r
    · rw [e] at h; exact h
    · rw [e] at h
      simp only at h ⊢
      rcases f : settle R served n r.items with _ | t
      · rw [f] at h; cases h
      · rw [ih (by omega) f]; rw [f] at h; exact h

/-- How a run gets from one feed to the next. -/
theorem settle_induct {P : List (FeedItem X) → Settled X → Prop} (stop : ∀ xs, round R served xs = none → P xs ⟨xs, [], false⟩)
    (go : ∀ xs r s, Step R served xs r → P r.items s → P xs ⟨s.items, r.dropped ++ s.dropped, r.swapped || s.swapped⟩)
    (n : Nat) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) : P xs s := by
  induction n generalizing xs s with
  | zero => cases h
  | succ n ih =>
    unfold settle at h
    rcases e : round R served xs with _ | r
    · rw [e] at h; cases h; exact stop xs e
    · rw [e] at h
      simp only at h
      rcases f : settle R served n r.items with _ | t
      · rw [f] at h; cases h
      · rw [f] at h; cases h
        exact go xs r t (round_step R served e) (ih f)

theorem settle_perm (n : Nat) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) : (s.items ++ s.dropped).Perm xs := by
  refine settle_induct R served (P := fun xs s => (s.items ++ s.dropped).Perm xs) (fun xs _ => by rw [List.append_nil]) (fun xs r s st ih => ?_) n h
  refine List.Perm.trans ?_ (step_perm R served st)
  refine List.Perm.trans ?_ (ih.append_right _)
  rw [List.append_assoc]
  exact List.perm_append_comm.append_left _

theorem settle_ads (n : Nat) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) : ∀ a ∈ s.dropped, isAd R a = true := by
  refine settle_induct R served (P := fun _ s => ∀ a ∈ s.dropped, isAd R a = true) (fun _ _ a h => by cases h) (fun xs r s st ih a m => ?_) n h
  rcases List.mem_append.1 m with m | m
  · cases st with
    | swap => cases m
    | drop i side b hot n at_ ad => rw [List.mem_singleton.1 m]; exact ad
  · exact ih a m

/-- Without a swap or a drop, the feed is as it was. -/
theorem settle_same (n : Nat) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) : s.swapped = false → s.dropped = [] → s.items = xs := by
  refine settle_induct R served (P := fun xs s => s.swapped = false → s.dropped = [] → s.items = xs) (fun _ _ _ _ => rfl) (fun xs r s st ih a m => ?_) n h
  cases st with
  | swap => cases a
  | drop i side b hot n at_ ad => cases m

/-! ## Order -/

/-- Everything but posts that were not served before. Only those are ever moved. -/
def still (i : FeedItem X) : Bool := match postOf i with | some p => served.contains p.tweetId | none => true

theorem step_order {xs : List (FeedItem X)} {r : Settled X} (h : Step R served xs r) : (r.items.filter (still served)).Sublist (xs.filter (still served)) ∧
    r.items.filter (fun i => still served i && !isAd R i) = xs.filter (fun i => still served i && !isAd R i) := by
  cases h with
  | swap i c side hot f =>
    have lt : i < xs.length := by obtain ⟨_, _, h, _⟩ := hot; exact (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨clt, far, _, y, p, x, a, hy, hp, _, el⟩ := findSwap_some lt f
    have tlt := target_lt hot clt far
    have tle : target i c side ≤ (xs.eraseIdx c).length := by rw [List.length_eraseIdx, ite_eq_left clt]; omega
    have new : still served y = false := by
      unfold eligible at el
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at el
      unfold still; rw [hp]; exact el.1.1.1.1
    have same (q : FeedItem X → Bool) (hq : q y = false) : (moved xs i side c).filter q = xs.filter q := by
      unfold moved; rw [hy]; simp only
      conv => rhs; rw [split_at hy]
      rw [insert_parts _ _ _ tle, List.filter_append, List.filter_cons, hq]
      simp only [Bool.false_eq_true, ite_false]
      rw [← List.filter_append, List.take_append_drop, erase_parts, List.filter_append, List.filter_append, List.filter_cons, hq]
      simp only [Bool.false_eq_true, ite_false]
    exact ⟨by rw [same _ new]; exact List.Sublist.refl _, same _ (by simp only [new, Bool.false_and])⟩
  | drop i side a hot n at_ ad =>
    refine ⟨(List.eraseIdx_sublist ..).filter _, ?_⟩
    simp only
    conv => rhs; rw [split_at at_]
    rw [erase_parts, List.filter_append, List.filter_append, List.filter_cons]
    simp only [ad, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]

theorem settle_order (n : Nat) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) :
    (s.items.filter (still served)).Sublist (xs.filter (still served)) ∧
    s.items.filter (fun i => still served i && !isAd R i) = xs.filter (fun i => still served i && !isAd R i) :=
  settle_induct R served (P := fun xs s => (s.items.filter (still served)).Sublist (xs.filter (still served)) ∧
      s.items.filter (fun i => still served i && !isAd R i) = xs.filter (fun i => still served i && !isAd R i))
    (fun _ _ => ⟨List.Sublist.refl _, rfl⟩) (fun _ _ _ st ih => ⟨ih.1.trans (step_order R served st).1, ih.2.trans (step_order R served st).2⟩) n h

/-! ## No ad next to a served post -/

theorem firstFrom_none (xs ys : List (FeedItem X)) (n : Nat) (h : firstFrom R served xs ys n = none) :
    ∀ j y, ys[j]? = some y → isAd R y = true → (before xs (n+j)).any (isServed served) = false ∧ xs[n+j+1]?.any (isServed served) = false := by
  induction ys generalizing n with
  | nil => intro j y h; cases h
  | cons z ys ih =>
    unfold firstFrom at h
    have rest (h : firstFrom R served xs ys (n+1) = none) (j : Nat) (y : FeedItem X) (hy : ys[j]? = some y) (ad : isAd R y = true) :
        (before xs (n+(j+1))).any (isServed served) = false ∧ xs[n+(j+1)+1]?.any (isServed served) = false := by
      have := ih (n+1) h j y hy ad
      rwa [show n + 1 + j = n + (j + 1) by omega] at this
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · next a b =>
          intro j y hy ad
          cases j with
          | zero => exact ⟨Bool.eq_false_iff.2 a, Bool.eq_false_iff.2 b⟩
          | succ j => exact rest h j y hy ad
    · next na =>
      intro j y hy ad
      cases j with
      | zero => cases hy; exact absurd ad na
      | succ j => exact rest h j y hy ad

/-- No two neighbours are an ad and a served post. -/
def Calm (xs : List (FeedItem X)) : Prop := ∀ i a b, xs[i]? = some a → xs[i+1]? = some b → touch R served a b = false

theorem round_calm {xs : List (FeedItem X)} (h : round R served xs = none) : Calm R served xs := by
  have h := firstFrom_none R served xs xs 0 (Option.map_eq_none_iff.1 h)
  intro i a b ha hb
  unfold touch
  cases x : isAd R a && isServed served b
  · cases y : isServed served a && isAd R b
    · rfl
    · have y := Bool.and_eq_true_iff.1 y
      have := (h (i+1) b hb y.2).1
      unfold before at this
      rw [Nat.zero_add, ite_eq_left (by omega), show i + 1 - 1 = i by omega, ha, Option.any_some, y.1] at this
      cases this
  · have x := Bool.and_eq_true_iff.1 x
    have := (h i a ha x.1).2
    rw [Nat.zero_add, hb, Option.any_some, x.2] at this
    cases this

theorem settle_calm (n : Nat) {xs : List (FeedItem X)} {s : Settled X} (h : settle R served n xs = some s) : Calm R served s.items :=
  settle_induct R served (P := fun _ s => Calm R served s.items) (fun _ e => round_calm R served e) (fun _ _ _ _ ih => ih) n h
end

end OuterFilter
