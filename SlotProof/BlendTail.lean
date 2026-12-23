import SlotProof.Blend

/-!
**`blend` from the count of the slots on.**
-/
namespace SlotProof
open Bridge (Rs)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ : X → Int}

theorem capacity_le (g n : Nat) : capacity g n ≤ 17 := by
  unfold capacity; split
  · omega
  · rename_i h
    refine Nat.le_trans (Nat.min_le_right ..) ?_
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]; omega

/-- The places of the ads: ad `k` that got a slot goes right after the upper post of slot `k`. -/
def spots (slots placed : List Nat) : List (Nat × Nat) := placed.zipIdx.map fun p => (slots.getD p.2 0 + 1, p.1)

theorem plan_of {ps : List Entry.Post} {ads : List X} {slots : List Nat} {d count : Nat} {g : Page X} (G : Good R ps ads slots d ads.length g) (gaps : Gaps 3 slots) (few : slots.length ≤ count)
    (fits : ∀ a ∈ slots, a + 2 ≤ min ps.length (35 - count)) : Plan R ps ads g.org (spots slots g.placed) := by
  have len : (spots slots g.placed).length = g.placed.length := by simp [spots]
  have le := G.le
  have at_ : ∀ k (h : k < (spots slots g.placed).length), ∃ h' : k < slots.length, (spots slots g.placed)[k] = (slots[k] + 1, g.placed[k]'(by omega)) := by
    intro k h
    refine ⟨by omega, ?_⟩
    unfold spots; simp [List.getElem?_eq_getElem (show k < slots.length by omega)]
  have lo : g.org.length = ps.length := by have := G.length; simpa using this
  have pair : ∀ i j (hi : i < (spots slots g.placed).length) (hj : j < (spots slots g.placed).length), i < j → (spots slots g.placed)[i].1 + 3 ≤ (spots slots g.placed)[j].1 ∧ (spots slots g.placed)[i].2 < (spots slots g.placed)[j].2 := by
    intro i j hi hj lt
    obtain ⟨a, e⟩ := at_ i hi
    obtain ⟨b, e'⟩ := at_ j hj
    rw [e, e']
    have := List.pairwise_iff_getElem.1 gaps i j a b lt
    have := List.pairwise_iff_getElem.1 G.up i j (by omega) (by omega) lt
    dsimp only; omega
  refine ⟨G.perm, ⟨List.pairwise_iff_getElem.2 fun i j hi hj lt => ⟨by have := (pair i j hi hj lt).1; omega, (pair i j hi hj lt).2⟩, ?_⟩, List.pairwise_iff_getElem.2 fun i j hi hj lt => (pair i j hi hj lt).1, ?_, by rw [len]; exact G.few, ?_⟩
  · intro b h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    obtain ⟨a, e⟩ := at_ k hk
    rw [e]
    have := fits _ (List.getElem_mem a)
    have := G.old _ (List.getElem_mem (show k < g.placed.length by omega))
    dsimp only; omega
  · intro b h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    obtain ⟨a, e⟩ := at_ k hk
    rw [e]
    have := fits _ (List.getElem_mem a)
    dsimp only; omega
  · intro b h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    obtain ⟨a, e⟩ := at_ k hk
    rw [e]
    have f := G.fits k _ _ (List.getElem?_eq_getElem (show k < g.placed.length by omega)) (List.getElem?_eq_getElem a)
    obtain ⟨x, -, -, hx, -⟩ := f _ (.inl rfl)
    refine ⟨x, hx, fun i hi => ?_⟩
    obtain ⟨x', o, p, hx', hz, hp, ok⟩ := f i (by dsimp only at hi; omega)
    rw [hx] at hx'; injection hx' with hx'; subst hx'
    exact ⟨o, p, by unfold Page.org; rw [List.getElem?_map, hz]; rfl, hp, ok⟩

/-- The text of `blend` from the call of `assign` on. -/
def lastText : Rs := match Src.blend with | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ t)))))))))))))) => t | _ => .nil

/-- The text of `blend` from `page_slots` on. -/
def blendTail : Rs := match Src.blend with | .fn _ _ _ (.blk (.cons _ (.cons _ (.cons _ (.cons _ t))))) => t | _ => .nil
def midText (k : Nat) : Rs := match blendTail with
  | .cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g (.cons h (.cons i _)))))))) =>
    if k = 0 then a else if k = 1 then b else if k = 2 then c else if k = 3 then d else if k = 4 then e else if k = 5 then f else if k = 6 then g else if k = 7 then h else i
  | _ => .nil
theorem mid_parts : blendTail = .cons (midText 0) (.cons (midText 1) (.cons (midText 2) (.cons (midText 3) (.cons (midText 4) (.cons (midText 5) (.cons (midText 6) (.cons (midText 7) (.cons (midText 8) lastText)))))))) := rfl
theorem run_seq_last (ev : Rs → M X (Val X)) (e : Rs) (s : St X) : seq ev (.cons e lastText) s = (do let _ ← ev e; seq ev lastText : M X (Val X)) s := rfl
def blendHead (k : Nat) : Rs := match Src.blend with
  | .fn _ _ _ (.blk (.cons a (.cons b (.cons c (.cons d _))))) => if k = 0 then a else if k = 1 then b else if k = 2 then c else d
  | _ => .nil
def blendParams : Rs := match Src.blend with | .fn _ p _ _ => p | _ => .nil
def blendType : Rs := match Src.blend with | .fn _ _ t _ => t | _ => .nil
theorem blend_parts : Src.blend = .fn "blend" blendParams blendType (.blk (.cons (blendHead 0) (.cons (blendHead 1) (.cons (blendHead 2) (.cons (blendHead 3) blendTail))))) := rfl
theorem run_seq_blend (ev : Rs → M X (Val X)) (e : Rs) (s : St X) : seq ev (.cons e blendTail) s = (do let _ ← ev e; seq ev blendTail : M X (Val X)) s := rfl

/-- The function comes back with `v`, and `t` is below it. -/
def Gives (o : Out X (Val X)) (v : Val X) (t : St X) : Prop := ∃ f, o = .ok v (f :: t) ∨ o = .ret v (f :: t)

def loadV (l : Load) (sp st : Val X) : Val X := .struct "UserAdLoad" [("keep_rate", .flt l.keep true), ("spacing", sp), ("even_spread", .bool false), ("first_slot", nat l.first), ("protect_first", .bool l.protect),
  ("seed", nat l.seed), ("state", st), ("page", .none)]

/-- `blend` from the call of `assign` on, for any slots with the gaps of `spread_slots`. -/
theorem assign_tail (W : Typed R place_) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} {slots : List Nat} (over : String) (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Val X)
    {count : Nat} (few : slots.length ≤ count) (gaps : Gaps 3 slots) (fits : ∀ a ∈ slots, a + 2 ≤ min ps.length (35 - count)) (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (hc : count ≤ 17) (ds : List (Val X)) (free : ∀ w ∈ ds, Free w) (n : Nat) :
    ∃ org B ds' o, Plan R ps ads org B ∧ ds'.length + B.length = ds.length + ads.length ∧
      Gives (seq (eval published R (n+218)) lastText (⟨[("overflow", .tag over), ("slots", .list (slots.map nat)), ("shown", v1), ("slot_count", v2), ("capacity", v3), ("safe_slots", v4), ("page_slots", v5), ("spacing", v6), ("load", v7), ("n", v8), ("scored_posts", .list (ps.map .post)),
        ("ads", .list (ads.map .load)), ("min_posts", v9), ("load", v10), ("drops", .ref rd)], "", "slot_spread"⟩ :: D (.list ds))) (.tup [.list (feedV ps ads org B), nat o]) (D (.list ds')) := by
  have lfew : (slots.map (nat : Nat → Val X)).length = slots.length := List.length_map ..
  obtain ⟨g, G, A⟩ := assign_runs W (H.up ⟨[("overflow", .tag over), ("slots", .list (slots.map nat)), ("shown", v1), ("slot_count", v2), ("capacity", v3), ("safe_slots", v4), ("page_slots", v5), ("spacing", v6), ("load", v7), ("n", v8), ("scored_posts", .list (ps.map .post)),
        ("ads", .list (ads.map .load)), ("min_posts", v9), ("load", v10), ("drops", .ref rd)], "", "slot_spread"⟩) (ps := ps) (ads := ads) (slots := slots) (ds := ds) over free (by omega) (fun a h => by have := fits a h; omega) gaps (by omega) (by omega) (n + 16)
  simp only [Nat.add_assoc, Nat.reduceAdd] at A
  have P := plan_of G gaps few fits
  refine ⟨g.org, spots slots g.placed, g.ds, slots.length, P, by have := G.each; simp only [spots, List.length_map, List.length_zipIdx]; omega, ?_⟩
  simp only [lastText, Src.blend]
  generalize hgone : leave (.list (ps.map .post) : Val X) = gone
  have lp : (g.placed.map (nat : Nat → Val X)).length = g.placed.length := List.length_map ..
  by_cases e : g.placed = []
  · have e' : g.placed.isEmpty = true := by simpa using e
    sums [H.len, borrow_posts, A, List.isEmpty_map, e', items_text, hgone, lfew]
    rw [show feedV ps ads g.org (spots slots g.placed) = numbered ps by simp [feedV, spots, e]]
    exact ⟨_, .inr rfl⟩
  have e' : g.placed.isEmpty = false := by simpa using e
  sums [H.len, borrow_posts, A, List.isEmpty_map, e', hgone, lfew]
  rw [mapM_all (g := fun v => match v with | .tup [.int k _, w] => .tup [nat (slots.getD k.toNat 0 + 1), w] | _ => .none)]
  · have ab : (((g.placed.map (nat : Nat → Val X)).zipIdx.map fun p => (.tup [.int p.2 false, p.1] : Val X)).map fun v : Val X => match v with | .tup [.int k _, w] => (.tup [nat (slots.getD k.toNat 0 + 1), w] : Val X) | _ => .none) =
        (spots slots g.placed).map fun b => (.tup [nat b.1, nat b.2] : Val X) := by
      unfold spots; rw [List.zipIdx_map, List.map_map, List.map_map, List.map_map]; rfl
    have ls : (spots slots g.placed).length ≤ count := by have := G.le; simp only [spots, List.length_map, List.length_zipIdx]; omega
    have Z := assemble_runs (R := R) (H.up ⟨[("ad_before", beforeV (spots slots g.placed)), ("placed", .list (g.placed.map nat)), ("organic", .list (g.org.map nat)), ("overflow", .tag over), ("slots", .list (slots.map nat)), ("shown", v1), ("slot_count", v2), ("capacity", v3), ("safe_slots", v4), ("page_slots", v5), ("spacing", v6), ("load", v7), ("n", v8), ("scored_posts", gone),
        ("ads", .list (ads.map .load)), ("min_posts", v9), ("load", v10), ("drops", .ref rd)], "", "slot_spread"⟩) P.perm P.places (fun b h => (P.room b h).2) (by omega) hp (by omega) g.ds (n + 156)
    have bb := borrows_map (X := X) ((spots slots g.placed).map fun b => .tup [nat b.1, nat b.2])
    rw [List.map_map] at bb
    have bb : borrows ((spots slots g.placed).map fun b => (.tup [nat b.1, nat b.2] : Val X)) = (spots slots g.placed).map fun b => .tup [nat b.1, nat b.2] := bb
    simp only [Nat.add_assoc, Nat.reduceAdd, beforeV, nat, Int.cast_ofNat_Int] at Z
    have ne : spots slots g.placed ≠ [] := fun h => e (by have := congrArg List.length h; simpa [spots] using this)
    have fv : feedV ps ads g.org (spots slots g.placed) = (mix ps ads (spots slots g.placed) (g.org.take (35 - (spots slots g.placed).length))).zipIdx.map fun p => shownV p.2 true p.1 := by unfold feedV; rw [ite_eq_right ne]
    rw [fv]
    sums [ab, bb, hgone, Z, lfew, H.len]
    exact ⟨_, .inl rfl⟩
  · intro v h
    obtain ⟨⟨w, k⟩, m, rfl⟩ := List.mem_map.1 h
    have hk := List.snd_lt_of_mem_zipIdx m
    have le := G.le
    simp only [List.length_map] at hk
    have hk' : k < slots.length := by omega
    obtain ⟨w', rfl⟩ : ∃ w' : Nat, w = nat w' := by rw [List.zipIdx_map] at m; obtain ⟨p, -, e⟩ := List.mem_map.1 m; exact ⟨p.1, (congrArg Prod.fst e).symm⟩
    have g1 : slots[k]? = some slots[k] := List.getElem?_eq_getElem hk'
    have g2 : slots.getD k 0 = slots[k] := by simp [g1]
    have := fits _ (List.getElem_mem hk')
    have g3 : (small ((slots[k] : Int) + 1) false : Res (Val X)) = .ok (nat (slots[k] + 1)) := small_is (by omega) (by omega)
    sums [H.len, g1, g2, g3]

theorem tail_blends (W : Typed R place_) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} (l : Load) (g : Nat) (sp st lp : Val X)
    (thins : ∀ (slots : List Nat), slots.length < 2 ^ 62 → ∃ kept, List.Sublist kept slots ∧ (l.whole R = true → kept = slots) ∧
      ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+30)) "UserAdLoad" "user_load" Src.thin [loadV l sp st, .list (slots.map nat)] (f :: s) = .ok (.list (kept.map nat)) (f :: s))
    (lf : leave (loadV l sp st) = loadV l sp st) (hsp : sp.borrow = sp) (hst : st.borrow = st)
    (hg : g < 2 ^ 62) (hf : l.first < 2 ^ 62) (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (ds : List (Val X)) (free : ∀ w ∈ ds, Free w) (n : Nat) :
    ∃ org B ds' o, Plan R ps ads org B ∧ ds'.length + B.length = ds.length + ads.length ∧
      Gives (seq (eval published R (n+218)) blendTail (⟨[("spacing", nat g), ("load", loadV l sp st), ("n", nat ps.length), ("scored_posts", .list (ps.map .post)), ("ads", .list (ads.map .load)), ("min_posts", nat 5), ("load", lp), ("drops", .ref rd)], "", "slot_spread"⟩ :: D (.list ds)))
        (.tup [.list (feedV ps ads org B), nat o]) (D (.list ds')) := by
  have cl := capacity_le g ps.length
  have p1 : ∀ k f s, runText (eval published R (k+20)) "" "neighbours" Src.pageCapacity [nat g, nat ps.length, .int 35 false] (f :: s) = .ok (nat (capacity g ps.length)) (f :: s) :=
    fun k f s => capacity_runs (R := R) g ps.length (by omega) (by omega) k f s
  have p2 := fun k f s => estimate_runs W ps ads (by omega) (by omega) k f s
  rw [mid_parts]
  simp only [midText, blendTail, Src.blend]
  simp only [loadV] at *
  sums [↓run_seq_last, H.len, List.length_map, borrow_posts, ↓p1, ↓p2, min_nat]
  generalize capacity g ps.length = cap at *
  generalize estimate R ps ads = est at *
  by_cases z : min (min cap ads.length) est = 0
  · have z' : ((min (min cap ads.length) est : Nat) : Int) = 0 := by omega
    by_cases y : ((min cap ads.length : Nat) : Int) = 0
    · refine ⟨_, [], ds ++ (ads.map .load).map (cutV R "AdDropReason::SpacingCap"), 0, plan_none ps ads, by simp, ?_⟩
      sums [min_nat, z', y]
      rw [mapM_all (g := cutV R "AdDropReason::SpacingCap") (fun v h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; sums [H.len, cutV])]
      sums [H.len, H.hits, H.far, inStack, items_text]
      exact ⟨_, .inr rfl⟩
    · refine ⟨_, [], ds ++ (ads.map .load).map (cutV R "AdDropReason::NoEligibleNeighbours"), 0, plan_none ps ads, by simp, ?_⟩
      sums [min_nat, z', y]
      rw [mapM_all (g := cutV R "AdDropReason::NoEligibleNeighbours") (fun v h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; sums [H.len, cutV])]
      sums [H.len, H.hits, H.far, inStack, items_text]
      exact ⟨_, .inr rfl⟩
  have z' : ¬ ((min (min cap ads.length) est : Nat) : Int) = 0 := by omega
  generalize hc : min (min cap ads.length) est = c at *
  have e1 : (small (35 - (c : Int)) false : Res (Val X)) = .ok (nat (35 - c)) := small_is (by omega) (by omega)
  have p3 := fun k f s => spread_runs (R := R) c g (min ps.length (35 - c)) l.first (by omega) (by omega) (by omega) (by omega) k f s
  have sl := spread_length c g (min ps.length (35 - c)) l.first
  obtain ⟨kept, sub, -, p4⟩ := thins (spread c g (min ps.length (35 - c)) l.first) (by omega)
  have kl := sub.length_le
  have T := fun over v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 => assign_tail (R := R) W H (ps := ps) (ads := ads) (slots := kept) over v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 (count := c) (by omega) (List.Pairwise.sublist sub (spread_gaps c g (min ps.length (35 - c)) l.first)) (fun a h => (spread_fits (sub.subset h)).2) (by omega) (by omega) (by omega) ds free n
  have lk : (kept.map (nat : Nat → Val X)).length = kept.length := List.length_map ..
  by_cases u1 : ((min cap ads.length : Nat) : Int) ≤ (c : Int)
  · sums [min_nat, hc, z', e1, ↓p3, ↓call_thin, ↓p4, lf, hsp, hst, ↓run_seq_last, u1, lk]
    exact T ..
  by_cases u2 : (kept.length : Int) < (c : Int)
  · sums [min_nat, hc, z', e1, ↓p3, ↓call_thin, ↓p4, lf, hsp, hst, ↓run_seq_last, u1, u2, lk]
    exact T ..
  · sums [min_nat, hc, z', e1, ↓p3, ↓call_thin, ↓p4, lf, hsp, hst, ↓run_seq_last, u1, u2, lk]
    exact T ..
end SlotProof
