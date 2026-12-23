import SlotProof.Drops
import SlotProof.Swap

/-!
**`assign`: which ad gets which slot, and which posts move.** From its text, for any page, ads and slots.
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ : X → Int} (W : Typed R place_)

abbrev rulesV (R : Reads X) (ads : List X) : List (Val X) := ads.map fun x => ruleV x (lowAd R x) (highAd R x)
theorem free_rules (ads : List X) : anyHolds true false (rulesV R ads) = false := free_each.2 fun v m => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; rfl
theorem borrow_rules (ads : List X) : borrows (rulesV R ads) = rulesV R ads := looks_free _ (free_rules ads)
theorem leave_rules (ads : List X) : leave (.list (rulesV R ads) : Val X) = .list (rulesV R ads) := leave_free (free_rules ads)

/-- What `assign` holds: the page as positions with their marks, the ads that got a slot, the free safe and low posts, and the checker. -/
structure Page (X : Type) where
  z : List (Nat × Bool)
  placed : List Nat
  safe : Nat
  low : Nat
  ts : List (Val X)
  ds : List (Val X)
abbrev Page.org (g : Page X) : List Nat := g.z.map (·.1)
abbrev Page.used (g : Page X) : List Bool := g.z.map (·.2)

/-- The variables of `assign` in its main loop. -/
def assignEnv (R : Reads X) (rd : Ref) (ps : List Entry.Post) (ads : List X) (slots : List Nat) (over : String) (sa : List Nat) (g : Page X) : List (String × Val X) :=
  [("placed", .list (g.placed.map nat)), ("used", .list (g.used.map .bool)), ("organic", .list (g.org.map nat)), ("low_free", nat g.low), ("safe_free", nat g.safe), ("counts", countsV R ps),
    ("sensitive_after", .list (sa.map nat)), ("rules", .list (rulesV R ads)), ("checker", checkerV ps g.ts), ("n", nat ps.length), ("posts", .list (ps.map .seen)), ("ads", .list (ads.map .load)),
    ("slots", .list (slots.map nat)), ("overflow", .tag over), ("drops", .ref rd)]

/-- The text of the main loop. -/
def roundText : Rs := match Src.assign with
  | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons (.forE _ _ b) _)))))))))))) => b
  | _ => .nil
abbrev itemV (R : Reads X) (p : X × Nat) : Val X := .tup [nat p.2, ruleV p.1 (lowAd R p.1) (highAd R p.1)]

/-- The class of the post at place `k` of the page. -/
def clsOf (R : Reads X) (ps : List Entry.Post) (k : Nat) : String := match ps[k]? with | some p => classOf R p | none => ""
/-- An unmarked post of class `c`. -/
def freeOf (R : Reads X) (ps : List Entry.Post) (c : String) (p : Nat × Bool) : Bool := !p.2 && clsOf R ps p.1 == c

/-- **What holds before ad `i`.** -/
structure Good (R : Reads X) (ps : List Entry.Post) (ads : List X) (slots : List Nat) (d i : Nat) (g : Page X) : Prop where
  /-- The page is a rearrangement of all posts. -/
  perm : g.org.Perm (List.range ps.length)
  /-- Only places next to a slot that is taken are marked. -/
  marks : ∀ (k o : Nat), g.z[k]? = some (o, true) → ∃ q a, q < g.placed.length ∧ slots[q]? = some a ∧ (k = a ∨ k = a + 1)
  le : g.placed.length ≤ slots.length
  /-- The ads that got a slot, in their order. -/
  up : g.placed.Pairwise (· < ·)
  old : ∀ j ∈ g.placed, j < i
  safe : g.safe = g.z.countP (freeOf R ps "PostClass::Safe")
  low : g.low = g.z.countP (freeOf R ps "PostClass::Low")
  few : moved g.org ≤ 4 * g.placed.length
  toks : Tokens R ps g.ts
  drops : ∀ w ∈ g.ds, Free w
  /-- Both posts of a slot may stand next to the ad that got it. -/
  fits : ∀ (q j a : Nat), g.placed[q]? = some j → slots[q]? = some a → ∀ k, (k = a ∨ k = a + 1) → ∃ x o p, ads[j]? = some x ∧ g.z[k]? = some (o, true) ∧ ps[o]? = some p ∧ Beside R x p
  /-- Each ad so far got a slot or a report. `d` reports were there before. -/
  each : g.ds.length + g.placed.length = d + i

theorem Good.length {ps : List Entry.Post} {ads : List X} {slots d i} {g : Page X} (G : Good R ps ads slots d i g) : g.z.length = ps.length := by have := G.perm.length_eq; simpa using this
theorem Good.inside {ps : List Entry.Post} {ads : List X} {slots d i} {g : Page X} (G : Good R ps ads slots d i g) : ∀ k ∈ g.org, k < ps.length := fun _ m => List.mem_range.1 (G.perm.mem_iff.1 m)
/-- One more report, and maybe other tokens. -/
theorem Good.more {ps : List Entry.Post} {ads : List X} {slots d i} {g : Page X} (G : Good R ps ads slots d i g) {ts} (Q : Tokens R ps ts) {w : Val X} (f : Free w) : Good R ps ads slots d (i+1) { g with ts := ts, ds := g.ds ++ [w] } where
  perm := G.perm
  marks := G.marks
  le := G.le
  up := G.up
  old j m := Nat.lt_succ_of_lt (G.old j m)
  safe := G.safe
  low := G.low
  few := G.few
  toks := Q
  fits := G.fits
  drops v m := by rcases List.mem_append.1 m with m | m; exact G.drops v m; rw [List.mem_singleton.1 m]; exact f
  each := by have := G.each; simp only [List.length_append, List.length_singleton]; omega

abbrev frameOf (R : Reads X) (rd : Ref) (ps : List Entry.Post) (ads : List X) (slots : List Nat) (over : String) (sa : List Nat) (g : Page X) : Frame X := ⟨assignEnv R rd ps ads slots over sa g, "", "slot_spread"⟩

/-- The round from the search for the first post on. -/
def tailText : Rs := match roundText with | .blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ t))))))) => t | _ => .nil
/-- What comes before: three checks and four numbers. -/
def headText (k : Nat) : Rs := match roundText with
  | .blk (.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g _))))))) => match k with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g
  | _ => .nil
theorem round_parts : roundText = .blk (.cons (headText 0) (.cons (headText 1) (.cons (headText 2) (.cons (headText 3) (.cons (headText 4) (.cons (headText 5) (.cons (headText 6) tailText))))))) := rfl
theorem run_seq_tail (ev : Rs → M X (Val X)) (e : Rs) (s : St X) : seq ev (.cons e tailText) s = (do let _ ← ev e; seq ev tailText : M X (Val X)) s := rfl
/-- The body of the loop that counts the two posts as used. -/
def countText : Rs := match tailText with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons (.forE _ _ b) _)))))) => b
  | _ => .nil

/-- The variables of a round. -/
def roundEnv (R : Reads X) (rd : Ref) (ps : List Entry.Post) (ads : List X) (slots : List Nat) (over : String) (sa : List Nat) (g : Page X) (i : Nat) (x : X) (a sl : Nat) (pl : Bool) : List (String × Val X) :=
  ("prefer_low", .bool pl) :: ("slots_left", nat sl) :: ("below", nat (a+1)) :: ("above", nat a) :: ("rule", ruleV x (lowAd R x) (highAd R x)) :: ("j", nat i) :: assignEnv R rd ps ads slots over sa g

theorem clsOf_cases (ps : List Entry.Post) {k : Nat} (h : k < ps.length) : clsOf R ps k = "PostClass::High" ∨ clsOf R ps k = "PostClass::Medium" ∨ clsOf R ps k = "PostClass::Low" ∨ clsOf R ps k = "PostClass::Safe" := by
  unfold clsOf; rw [List.getElem?_eq_getElem h]; exact classOf_cases R _

theorem write_swap (l : List Nat) {i j : Nat} (hi : i < l.length) (hj : j < l.length) : write "swap" (.list (l.map nat) : Val X) [nat i, nat j] = .ok (.unit, .list ((swapAt l i j).map nat)) := by
  show (match (l.map (nat : Nat → Val X))[(i : Int).toNat]?, (l.map (nat : Nat → Val X))[(j : Int).toNat]? with
    | .some u, .some w => .ok (.unit, .list (((l.map nat).set (i : Int).toNat w).set (j : Int).toNat u))
    | _, _ => .error .panic : Res (Val X × Val X)) = _
  rw [swapAt_map]; unfold swapAt
  rw [Int.toNat_natCast, Int.toNat_natCast, List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hj)]

/-- The page after ad `i` got the slot at `a`, with the posts `u` from `f` and `w` from `h` next to it. -/
def Page.put (R : Reads X) (ps : List Entry.Post) (g : Page X) (i a f h u w : Nat) (ts : List (Val X)) : Page X where
  z := putAd g.z a f h u w
  placed := g.placed ++ [i]
  safe := g.safe - (if clsOf R ps u = "PostClass::Safe" then 1 else 0) - (if clsOf R ps w = "PostClass::Safe" then 1 else 0)
  low := g.low - (if clsOf R ps u = "PostClass::Low" then 1 else 0) - (if clsOf R ps w = "PostClass::Low" then 1 else 0)
  ts := ts
  ds := g.ds

/-- **The ad `i` got the slot at `a`.** -/
theorem Good.put {ps : List Entry.Post} {ads : List X} {slots d i} {g : Page X} (G : Good R ps ads slots d i g) {a f h u w x y : Nat} (hs : slots[g.placed.length]? = some a) (ha : g.z[a]? = some (x, false)) (hb : g.z[a+1]? = some (y, false)) (hf : g.z[f]? = some (u, false)) (hg : g.z[h]? = some (w, false))
    (h1 : f ≠ a + 1) (h2 : h ≠ a) (h3 : h ≠ f) {ts} (Q : Tokens R ps ts) {v : X} (hv : ads[i]? = some v) (su : ∃ p, ps[u]? = some p ∧ Beside R v p) (sw : ∃ p, ps[w]? = some p ∧ Beside R v p) :
    (clsOf R ps u = "PostClass::Safe" → 0 < g.safe) ∧ (clsOf R ps u = "PostClass::Low" → 0 < g.low) ∧
    (clsOf R ps w = "PostClass::Safe" → 0 < g.safe - (if clsOf R ps u = "PostClass::Safe" then 1 else 0)) ∧ (clsOf R ps w = "PostClass::Low" → 0 < g.low - (if clsOf R ps u = "PostClass::Low" then 1 else 0)) ∧
    Good R ps ads slots d (i+1) (g.put R ps i a f h u w ts) := by
  have fs := put_free ha hb hf hg h1 h2 h3 (freeOf R ps "PostClass::Safe") fun v => rfl
  have fl := put_free ha hb hf hg h1 h2 h3 (freeOf R ps "PostClass::Low") fun v => rfl
  rw [← G.safe] at fs; rw [← G.low] at fl
  have r : ∀ (c : String) (v : Nat), (freeOf R ps c (v, false) = true) = (clsOf R ps v = c) := by intro c v; simp [freeOf]
  simp only [r] at fs fl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · rw [h] at fs; simp only [ite_true] at fs; omega
  · rw [h] at fl; simp only [ite_true] at fl; omega
  · rw [ite_eq_left h] at fs; omega
  · rw [ite_eq_left h] at fl; omega
  · unfold Page.put; refine { perm := ?_, marks := ?_, le := ?_, up := ?_, old := ?_, safe := ?_, low := ?_, few := ?_, toks := Q, drops := G.drops, fits := ?_, each := by have := G.each; simp only [List.length_append, List.length_singleton]; omega }
    · exact (put_perm ha hb hf hg h1 h2 h3).trans G.perm
    · intro k o e
      rw [put_get ha hb hf hg h1 h2 h3] at e
      have here : ∀ k, (k = a ∨ k = a + 1) → ∃ q b, q < (g.placed ++ [i]).length ∧ slots[q]? = some b ∧ (k = b ∨ k = b + 1) := fun k hk => ⟨g.placed.length, a, by simp, hs, hk⟩
      by_cases c1 : k = a + 1
      · exact here k (.inr c1)
      by_cases c2 : k = a
      · exact here k (.inl c2)
      rw [ite_eq_right c1, ite_eq_right c2] at e
      by_cases c3 : k = h
      · simp [c3] at e
      rw [ite_eq_right c3] at e
      by_cases c4 : k = f
      · simp [c4] at e
      rw [ite_eq_right c4] at e
      obtain ⟨q, b, hq, hb, hk⟩ := G.marks k o e
      exact ⟨q, b, by simp; omega, hb, hk⟩
    · have := (List.getElem?_eq_some_iff.1 hs).1
      rw [List.length_append]; exact this
    · rw [List.pairwise_append]
      refine ⟨G.up, by simp, fun b m c m' => ?_⟩
      rw [List.mem_singleton.1 m']; exact G.old b m
    · intro j m
      rcases List.mem_append.1 m with m | m
      · exact Nat.lt_succ_of_lt (G.old j m)
      · rw [List.mem_singleton.1 m]; omega
    · dsimp only; omega
    · dsimp only; omega
    · have := put_moved ha hb hf hg h1 h2 h3
      have := G.few
      show moved ((putAd g.z a f h u w).map (·.1)) ≤ 4 * (g.placed ++ [i]).length
      rw [List.length_append]; simp only [Page.org] at this; simp only [List.length_singleton]; omega
    · intro q j b hj hb' k hk
      show ∃ x o p, ads[j]? = some x ∧ (putAd g.z a f h u w)[k]? = some (o, true) ∧ ps[o]? = some p ∧ Beside R x p
      rw [put_get ha hb hf hg h1 h2 h3]
      by_cases c : q < g.placed.length
      · have hj : g.placed[q]? = some j := by simpa [List.getElem?_append_left c] using hj
        obtain ⟨x', o, p, e1, e2, e3, e4⟩ := G.fits q j b hj hb' k hk
        have no : ∀ {k' v'}, g.z[k']? = some (v', false) → k ≠ k' := by rintro k' v' e rfl; rw [e2] at e; simp at e
        rw [ite_eq_right (no hb), ite_eq_right (no ha), ite_eq_right (no hg), ite_eq_right (no hf)]
        exact ⟨x', o, p, e1, e2, e3, e4⟩
      · have q' := (List.getElem?_eq_some_iff.1 hj).1
        simp only [List.length_append, List.length_singleton] at q'
        obtain rfl : q = g.placed.length := by omega
        have : i = j := by simpa using hj
        subst this
        rw [hs] at hb'; injection hb' with hb'; subst hb'
        obtain ⟨p, hp, bp⟩ := su
        obtain ⟨p', hp', bp'⟩ := sw
        rcases hk with rfl | rfl
        · exact ⟨v, u, p, hv, by rw [ite_eq_right (by omega), ite_eq_left rfl], hp, bp⟩
        · exact ⟨v, w, p', hv, by rw [ite_eq_left rfl], hp', bp'⟩

include W
/-- One of the two posts next to the ad is counted as used. -/
theorem count_runs {rd : Ref} {ps : List Entry.Post} {ads : List X} {slots : List Nat} {over : String} {sa : List Nat} {g : Page X} (Q : Tokens R ps g.ts) {i : Nat} {x : X} {a sl : Nat} {pl : Bool} {u w k o : Nat} (hk : g.org[k]? = some o) (ho : o < ps.length)
    (hs : g.safe < 2 ^ 62) (hl : g.low < 2 ^ 62) (h1 : clsOf R ps o = "PostClass::Safe" → 0 < g.safe) (h2 : clsOf R ps o = "PostClass::Low" → 0 < g.low) (n : Nat) (s : St X) :
    let E := fun (g : Page X) => (⟨("second", nat w) :: ("first", nat u) :: roundEnv R rd ps ads slots over sa g i x a sl pl, "", "slot_spread"⟩ :: s : St X)
    inBlock (do bindTo (.var "position") (nat k); let _ ← eval published R (n+60) countText; pure ()) (E g) =
      .ok () (E { g with safe := g.safe - (if clsOf R ps o = "PostClass::Safe" then 1 else 0), low := g.low - (if clsOf R ps o = "PostClass::Low" then 1 else 0) }) := by
  obtain ⟨p, hp⟩ : ∃ p, ps[o]? = some p := ⟨_, List.getElem?_eq_getElem ho⟩
  have hc : clsOf R ps o = classOf R p := by unfold clsOf; rw [hp]
  simp only [countText, tailText, roundText, Src.assign, roundEnv, assignEnv]
  rcases clsOf_cases (R := R) ps ho with h | h | h | h
  · have h' := hc ▸ h
    sums [hk, ↓call_class, class_runs W Q hp, Q.look, h', h, Nat.sub_zero]
  · have h' := hc ▸ h
    sums [hk, ↓call_class, class_runs W Q hp, Q.look, h', h, Nat.sub_zero]
  · have h' := hc ▸ h
    have := h2 h
    have e : (small ((g.low : Int) - 1) false : Res (Val X)) = .ok (nat (g.low - 1)) := small_is (by omega) (by omega)
    sums [hk, ↓call_class, class_runs W Q hp, Q.look, h', h, Nat.sub_zero, e]
  · have h' := hc ▸ h
    have := h1 h
    have e : (small ((g.safe : Int) - 1) false : Res (Val X)) = .ok (nat (g.safe - 1)) := small_is (by omega) (by omega)
    sums [hk, ↓call_class, class_runs W Q hp, Q.look, h', h, Nat.sub_zero, e]

theorem tail_runs {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} {slots : List Nat} (over : String) (hp : ps.length < 2 ^ 62) (inPage : ∀ a ∈ slots, a + 2 ≤ ps.length) (gaps : Gaps 3 slots)
    (sa : List Nat) {d i : Nat} {x : X} {g : Page X} (G : Good R ps ads slots d i g) (hx : ads[i]? = some x) {a : Nat} (ha : slots[g.placed.length]? = some a) (sl : Nat) (pl : Bool) (n : Nat) :
    ∃ g', Good R ps ads slots d (i+1) g' ∧ ∃ (o : St X → Out X (Val X)) (E : List (String × Val X)), (o = .cont ∧ E = [] ∨ (∃ u, o = .cont ∧ E = [("first", nat u)]) ∨ ∃ u w, o = .ok .unit ∧ E = [("second", nat w), ("first", nat u)]) ∧
      seq (eval published R (n+170)) tailText (⟨roundEnv R rd ps ads slots over sa g i x a sl pl, "", "slot_spread"⟩ :: D (.list g.ds)) = o (⟨E ++ roundEnv R rd ps ads slots over sa g' i x a sl pl, "", "slot_spread"⟩ :: D (.list g'.ds)) := by
  have ll := G.length
  have lo : g.org.length = ps.length := by simp [ll]
  have lu : g.used.length = g.org.length := by simp
  have room := inPage a (List.mem_of_getElem? ha)
  have clear : ∀ k, (k = a ∨ k = a + 1) → ∃ v, g.z[k]? = some (v, false) := by
    intro k hk
    have : k < g.z.length := by omega
    cases e : g.z[k]? with
    | none => rw [List.getElem?_eq_none_iff] at e; omega
    | some v =>
      obtain ⟨o, t⟩ := v; cases t with
      | false => exact ⟨o, rfl⟩
      | true =>
        obtain ⟨q, b, hq, hb, hk'⟩ := G.marks k o e
        obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hb
        obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 ha
        have := List.pairwise_iff_getElem.1 gaps q _ h1 h2 hq
        omega
  obtain ⟨x0, za⟩ := clear a (.inl rfl)
  obtain ⟨y0, zb⟩ := clear (a+1) (.inr rfl)
  let lft : List (String × Val X) := [("prefer_low", .bool pl), ("slots_left", nat sl), ("below", nat (a+1)), ("above", nat a), ("rule", ruleV x (lowAd R x) (highAd R x)), ("j", nat i), ("placed", .list (g.placed.map nat)), ("used", .list (g.used.map .bool)), ("organic", .list (g.org.map nat)), ("low_free", nat g.low), ("safe_free", nat g.safe), ("counts", countsV R ps),
    ("sensitive_after", .list (sa.map nat)), ("rules", .list (rulesV R ads))]
  let rgt : List (String × Val X) := [("n", nat ps.length), ("posts", .list (ps.map .seen)), ("ads", .list (ads.map .load)), ("slots", .list (slots.map nat)), ("overflow", .tag over), ("drops", .ref rd)]
  have hole1 := hole_var lft rgt "checker" "" "slot_spread" (D (.list g.ds))
  rw [H.len] at hole1
  obtain ⟨o1, ts1, Q1, good1, e1⟩ := pick_runs W hole1 G.toks x (lowAd R x) (highAd R x) (ix := a) (org := g.org) (used := g.used) [a+1] pl hp G.inside lo lu (by omega) (n + 38)
  simp only [lft, rgt, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil] at e1
  simp only [tailText, roundText, Src.assign, roundEnv, assignEnv]
  cases o1 with
  | none =>
    obtain ⟨w, ts2, Q2, fw, e2⟩ := unpaired_runs W hole1 Q1 x (lowAd R x) (highAd R x) (org := g.org) (used := g.used) hp G.inside lo (n + 65)
    simp only [lft, rgt, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd] at e2
    refine ⟨_, G.more Q2 fw, .cont, [], .inl ⟨rfl, rfl⟩, ?_⟩
    sums [H.len, leave_rule, e1, e2, H.hits, H.far, inStack]
  | some f =>
    obtain ⟨hf, uf, nf, o1, q1, so1, sp1, sb1⟩ := good1 f rfl
    obtain ⟨u, zf⟩ : ∃ u, g.z[f]? = some (u, false) := by rw [List.getElem?_map] at uf; obtain ⟨⟨u, t⟩, e, rfl⟩ := Option.map_eq_some_iff.1 uf; exact ⟨u, e⟩
    have hole2 := hole_var (("first", nat f) :: lft) rgt "checker" "" "slot_spread" (D (.list g.ds))
    rw [H.len] at hole2
    obtain ⟨o2, ts2, Q2, good2, e2⟩ := pick_runs W hole2 Q1 x (lowAd R x) (highAd R x) (ix := a+1) (org := g.org) (used := g.used) [a, f] pl hp G.inside lo lu (by omega) (n + 38)
    simp only [lft, rgt, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil] at e2
    cases o2 with
    | none =>
      obtain ⟨w, ts3, Q3, fw, e3⟩ := unpaired_runs W hole2 Q2 x (lowAd R x) (highAd R x) (org := g.org) (used := g.used) hp G.inside lo (n + 65)
      simp only [lft, rgt, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd] at e3
      refine ⟨_, G.more Q3 fw, .cont, [("first", nat f)], .inr (.inl ⟨f, rfl, rfl⟩), ?_⟩
      sums [H.len, leave_rule, e1, e2, e3, H.hits, H.far, inStack]
    | some h =>
      obtain ⟨hg, ug, ng, o2, q2, so2, sp2, sb2⟩ := good2 h rfl
      obtain ⟨w, zg⟩ : ∃ u, g.z[h]? = some (u, false) := by rw [List.getElem?_map] at ug; obtain ⟨⟨u, t⟩, e, rfl⟩ := Option.map_eq_some_iff.1 ug; exact ⟨u, e⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nf ng
      have su : ∃ p, ps[u]? = some p ∧ Beside R x p := by rw [List.getElem?_map, zf] at so1; injection so1 with so1; subst so1; exact ⟨q1, sp1, sb1⟩
      have sw : ∃ p, ps[w]? = some p ∧ Beside R x p := by rw [List.getElem?_map, zg] at so2; injection so2 with so2; subst so2; exact ⟨q2, sp2, sb2⟩
      obtain ⟨p1, p2, p3, p4, G'⟩ := G.put ha za zb zf zg nf ng.1 ng.2 Q2 hx su sw
      let g1 : Page X := { g with z := putAd g.z a f h u w, ts := ts2 }
      have O : swapAt (swapAt g.org a f) (a+1) h = g1.org := (put_org za zb zf zg nf ng.1 ng.2).symm
      have U : ((g.used.map (.bool : Bool → Val X)).set a (.bool true)).set (a+1) (.bool true) = g1.used.map .bool := by rw [show g1.used = (g.used.set a true).set (a+1) true from put_used za zb zf zg, List.map_set, List.map_set]
      have u1 : (g.used.map (.bool : Bool → Val X))[a]? = some (.bool false) := by rw [List.getElem?_map, List.getElem?_map, za]; rfl
      have u2 : ((g.used.map (.bool : Bool → Val X)).set a (.bool true))[a+1]? = some (.bool false) := by rw [List.getElem?_set, ite_eq_right (by omega), List.getElem?_map, List.getElem?_map, zb]; rfl
      have s1 := write_swap (X := X) g.org (i := a) (j := f) (by omega) hf
      have s2 := write_swap (X := X) (swapAt g.org a f) (i := a+1) (j := h) (by rw [swapAt_length]; omega) (by rw [swapAt_length]; exact hg)
      have k1 : g1.org[a]? = some u := by rw [List.getElem?_map, put_get za zb zf zg nf ng.1 ng.2, ite_eq_right (by omega), ite_eq_left rfl]; rfl
      have k2 : g1.org[a+1]? = some w := by rw [List.getElem?_map, put_get za zb zf zg nf ng.1 ng.2, ite_eq_left rfl]; rfl
      have iu : u < ps.length := G.inside u (List.mem_map.2 ⟨_, List.mem_of_getElem? zf, rfl⟩)
      have iw : w < ps.length := G.inside w (List.mem_map.2 ⟨_, List.mem_of_getElem? zg, rfl⟩)
      have fs : g.safe ≤ ps.length := by rw [G.safe, ← ll]; exact List.countP_le_length
      have fl : g.low ≤ ps.length := by rw [G.low, ← ll]; exact List.countP_le_length
      have c1 := count_runs W (rd := rd) (ads := ads) (slots := slots) (over := over) (sa := sa) (g := g1) Q2 (i := i) (x := x) (a := a) (sl := sl) (pl := pl) (u := f) (w := h) k1 iu (by show g.safe < _; omega) (by show g.low < _; omega) p1 p2 (n + 109) (D (.list g.ds))
      have c2 := count_runs W (rd := rd) (ads := ads) (slots := slots) (over := over) (sa := sa) (g := { g1 with safe := g.safe - (if clsOf R ps u = "PostClass::Safe" then 1 else 0), low := g.low - (if clsOf R ps u = "PostClass::Low" then 1 else 0) }) Q2 (i := i) (x := x) (a := a) (sl := sl) (pl := pl) (u := f) (w := h) k2 iw
        (by show g.safe - _ < _; omega) (by show g.low - _ < _; omega) p3 p4 (n + 109) (D (.list g.ds))
      let E := fun (k : Page X) => (⟨("second", nat h) :: ("first", nat f) :: roundEnv R rd ps ads slots over sa k i x a sl pl, "", "slot_spread"⟩ :: D (.list g.ds) : St X)
      have L : loop (fun v => do bindTo (.var "position") v; let _ ← eval published R (n+109+60) countText; pure ()) [nat a, nat (a+1)] (E g1) = .ok .unit (E (g.put R ps i a f h u w ts2 |> fun k => { k with placed := g.placed })) := by
        rw [run_loop1]; dsimp only; rw [c1]; dsimp only; rw [run_loop1, c2]; dsimp only; rw [run_loop0]; rfl
      refine ⟨_, G', .ok .unit, [("second", nat h), ("first", nat f)], .inr (.inr ⟨f, h, rfl, rfl⟩), ?_⟩
      simp only [countText, tailText, roundText, Src.assign, roundEnv, assignEnv, E, g1, Page.put] at L
      sums [H.len, leave_rule, e1, e2, H.hits, H.far, inStack, ↓s1, ↓s2, O, inList_at _ u1, inList_at _ u2, U]
      rw [L]
      sums [Page.put, List.map_append, List.map_cons, List.map_nil]

theorem round_runs {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} {slots : List Nat} (over : String) (hp : ps.length < 2 ^ 62) (hs : slots.length < 2 ^ 62) (hads : ads.length < 2 ^ 62) (inPage : ∀ a ∈ slots, a + 2 ≤ ps.length) (gaps : Gaps 3 slots)
    {sa : List Nat} (len : sa.length = ads.length + 1) {d i : Nat} {x : X} (hx : ads[i]? = some x) {g : Page X} (G : Good R ps ads slots d i g) (n : Nat) :
    ∃ g', Good R ps ads slots d (i+1) g' ∧ ∃ o : St X → Out X Unit, (o = .ok () ∨ o = .cont) ∧
      inBlock (do bindTo (.tup (.cons (.var "j") (.cons (.var "rule") .nil))) (itemV R (x, i)); let _ ← eval published R (n+198) roundText; pure ()) (frameOf R rd ps ads slots over sa g :: D (.list g.ds)) = o (frameOf R rd ps ads slots over sa g' :: D (.list g'.ds)) := by
  have ll := G.length
  have cs := count_le R "PostClass::Safe" ps
  have fs : g.safe ≤ ps.length := by rw [G.safe, ← ll]; exact List.countP_le_length
  have fl : g.low ≤ ps.length := by rw [G.low, ← ll]; exact List.countP_le_length
  have e1 : (small ((g.safe : Int) + (g.low : Int)) false : Res (Val X)) = .ok (nat (g.safe + g.low)) := small_is (by omega) (by omega)
  rw [round_parts]
  simp only [headText, roundText, Src.assign, frameOf, assignEnv]
  by_cases c1 : slots.length ≤ g.placed.length
  · have c1' : (slots.length : Int) ≤ (g.placed.length : Int) := by omega
    exact ⟨_, G.more G.toks (borrow_free (R.function "dropped_ad" [.load x, .tag over])), .cont, .inr rfl, by sums [List.length_map, c1', leave_rule, H.hits, H.len, H.far, inStack]⟩
  have c1' : ¬ (slots.length : Int) ≤ (g.placed.length : Int) := by omega
  by_cases c2 : highAd R x = false ∧ g.safe + g.low < 2
  · obtain ⟨h, c2⟩ := c2
    have c2' : ((g.safe + g.low : Nat) : Int) < 2 := by omega
    exact ⟨_, G.more G.toks (borrow_free (R.function "dropped_ad" [.load x, .tag "AdDropReason::NoEligibleNeighbours"])), .cont, .inr rfl, by sums [List.length_map, c1', c2', e1, h, leave_rule, H.hits, H.len, H.far, inStack]⟩
  have second : ∀ v, highAd R x = v → v = true ∨ v = false ∧ ¬ ((g.safe + g.low : Nat) : Int) < 2 := by
    intro v e; cases v with
    | true => exact .inl rfl
    | false => exact .inr ⟨rfl, fun h => c2 ⟨e, by omega⟩⟩
  have back : borrowFields [("posts", .list (ps.map .seen)), ("tokens", .list g.ts)] = [("posts", .list (ps.map .seen)), ("tokens", .list g.ts)] := by simp [borrowFields, Val.borrow, borrow_seen, G.toks.look]
  by_cases c3 : lowAd R x = true ∧ g.safe < 2
  · obtain ⟨h, c3⟩ := c3
    have c3' : (g.safe : Int) < 2 := by omega
    obtain ⟨w, fw, e⟩ := shortage_runs W G.toks x (org := g.org) (used := g.used) G.inside (n + 132) (⟨("rule", ruleV x (lowAd R x) (highAd R x)) :: ("j", nat i) :: assignEnv R rd ps ads slots over sa g, "", "slot_spread"⟩ :: D (.list g.ds))
    simp only [assignEnv, h] at e
    refine ⟨_, G.more G.toks fw, .cont, .inr rfl, ?_⟩
    rcases second _ rfl with hh | ⟨hh, c2'⟩
    · rw [hh] at e; sums [List.length_map, c1', c3', e1, h, hh, leave_rule, H.hits, H.len, H.far, inStack, G.toks.look, e]
    · rw [hh] at e; sums [List.length_map, c1', c2', c3', e1, h, hh, leave_rule, H.hits, H.len, H.far, inStack, G.toks.look, e]
  have third : ∀ v, lowAd R x = v → v = false ∨ v = true ∧ ¬ (g.safe : Int) < 2 := by
    intro v e; cases v with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl, fun h => c3 ⟨e, by omega⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, slots[g.placed.length]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have room := inPage a (List.mem_of_getElem? ha)
  have ii := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨v, hv⟩ : ∃ v, sa[i+1]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have b1 : (small ((a : Int) + 1) false : Res (Val X)) = .ok (nat (a + 1)) := small_is (by omega) (by omega)
  have b2 : (small ((slots.length : Int) - (g.placed.length : Int)) false : Res (Val X)) = .ok (nat (slots.length - g.placed.length)) := small_is (by omega) (by omega)
  have b3 : (small (((slots.length - g.placed.length : Nat) : Int) - 1) false : Res (Val X)) = .ok (nat (slots.length - g.placed.length - 1)) := small_is (by omega) (by omega)
  have b4 : (small ((i : Int) + 1) false : Res (Val X)) = .ok (nat (i + 1)) := small_is (by omega) (by omega)
  have b5 : (small ((g.safe / 2 : Nat) : Int) false : Res (Val X)) = .ok (nat (g.safe / 2)) := small_is rfl (by omega)
  have t2 : ∀ a : Nat, Int.tdiv (a : Int) 2 = ((a / 2 : Nat) : Int) := fun _ => rfl
  obtain ⟨pl, hpl⟩ : ∃ pl, pl = (!lowAd R x && (decide ((0 : Int) < (g.low : Int)) && decide (((g.safe / 2 : Nat) : Int) < ((min (slots.length - g.placed.length - 1) v : Nat) : Int)))) := ⟨_, rfl⟩
  obtain ⟨g', G', o, E, ho, T⟩ := tail_runs W H (ads := ads) over hp inPage gaps sa (x := x) G hx ha (slots.length - g.placed.length - 1) pl (n + 27)
  simp only [roundEnv, assignEnv, Nat.add_assoc, Nat.reduceAdd] at T
  refine ⟨g', G', match o (D (.list g'.ds)) with | .cont _ => .cont | _ => .ok (), ?_, ?_⟩
  · rcases ho with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
  rcases third _ rfl with h | ⟨h, c3'⟩ <;> rcases second _ rfl with hh | ⟨hh, c2'⟩ <;> rw [h, hh] at T <;> rw [h] at hpl
  · by_cases d1 : (0 : Int) < (g.low : Int)
    · simp only [d1, Bool.not_false, Bool.true_and, decide_true] at hpl; subst hpl
      sums [List.length_map, c1', e1, h, hh, leave_rule, H.len, ↓run_seq_tail, ha, b1, b2, b3, b4, b5, t2, hv, min_nat, d1, T]
      rcases ho with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;> rfl
    · simp only [d1, Bool.not_false, Bool.true_and, decide_false, Bool.false_and] at hpl; subst hpl
      sums [List.length_map, c1', e1, h, hh, leave_rule, H.len, ↓run_seq_tail, ha, b1, b2, b3, b4, b5, t2, hv, min_nat, d1, T]
      rcases ho with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;> rfl
  · by_cases d1 : (0 : Int) < (g.low : Int)
    · simp only [d1, Bool.not_false, Bool.true_and, decide_true] at hpl; subst hpl
      sums [List.length_map, c1', c2', e1, h, hh, leave_rule, H.len, ↓run_seq_tail, ha, b1, b2, b3, b4, b5, t2, hv, min_nat, d1, T]
      rcases ho with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;> rfl
    · simp only [d1, Bool.not_false, Bool.true_and, decide_false, Bool.false_and] at hpl; subst hpl
      sums [List.length_map, c1', c2', e1, h, hh, leave_rule, H.len, ↓run_seq_tail, ha, b1, b2, b3, b4, b5, t2, hv, min_nat, d1, T]
      rcases ho with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;> rfl
  · simp only [Bool.not_true, Bool.false_and] at hpl; subst hpl
    sums [List.length_map, c1', c3', e1, h, hh, leave_rule, H.len, ↓run_seq_tail, ha, b1, b2, b3, b4, b5, t2, hv, min_nat, T]
    rcases ho with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;> rfl
  · simp only [Bool.not_true, Bool.false_and] at hpl; subst hpl
    sums [List.length_map, c1', c3', c2', e1, h, hh, leave_rule, H.len, ↓run_seq_tail, ha, b1, b2, b3, b4, b5, t2, hv, min_nat, T]
    rcases ho with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;> rfl

end SlotProof
