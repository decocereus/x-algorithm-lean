import SlotSpread

/-!
**No ad before the first slot.** `first_slot` of `UserAdLoad` is where the blender starts to plan. Here: for every page and every fair load, each ad in the list has more than `first_slot` posts before it (`posts_before`), and a later start
leaves room for fewer ads (`ads_after`). `SlotSpread` says nothing of this, because the plan in its proofs forgets the slots.

So the plan has to carry one more fact, `Late`. The seven theorems from `assign_tail` to `runs_with_ads` are those of the same names in `SlotProof`, with the same proofs and with this fact beside `Plan`. They are copies because the
originals hide the slots behind an `∃`. New are `spots_from`, where the fact comes from, and what follows the copies.
-/
namespace SlotProof.First
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou

variable {X : Type} {R : Reads X} {place_ key : X → Int}

/-- A plan in which each ad comes after more than `k` posts. -/
def Late (R : Reads X) (ps : List Entry.Post) (ads : List X) (k : Nat) (org : List Nat) (B : List (Nat × Nat)) : Prop := Plan R ps ads org B ∧ ∀ b ∈ B, k < b.1

theorem late_none (ps : List Entry.Post) (ads : List X) (k : Nat) : Late R ps ads k (List.range ps.length) [] := ⟨plan_none ps ads, fun _ m => by cases m⟩

/-- **If no slot is before `k`, each ad has more than `k` posts before it.** -/
theorem spots_from {slots placed : List Nat} {k : Nat} (le : placed.length ≤ slots.length) (from_ : ∀ a ∈ slots, k ≤ a) : ∀ b ∈ spots slots placed, k < b.1 := by
  intro b h
  obtain ⟨⟨j, i⟩, m, rfl⟩ := List.mem_map.1 h
  have hj : i < placed.length := by simpa using List.snd_lt_of_mem_zipIdx m
  have hi : i < slots.length := Nat.lt_of_lt_of_le hj le
  have low := from_ _ (List.getElem_mem hi)
  have g1 : slots[i]? = some slots[i] := List.getElem?_eq_getElem hi
  have g2 : slots.getD i 0 = slots[i] := by simp [g1]
  show k < slots.getD i 0 + 1
  rw [g2]; omega

/-! ## The copies -/

/-- `assign_tail`, where no slot is before `k`. -/
theorem assign_tail (W : Typed R place_) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} {slots : List Nat} (over : String) (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Val X)
    {count : Nat} (few : slots.length ≤ count) (gaps : Gaps 3 slots) (fits : ∀ a ∈ slots, a + 2 ≤ min ps.length (35 - count)) {k : Nat} (from_ : ∀ a ∈ slots, k ≤ a) (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (hc : count ≤ 17) (ds : List (Val X)) (free : ∀ w ∈ ds, Free w) (n : Nat) :
    ∃ org B ds' o, Late R ps ads k org B ∧ ds'.length + B.length = ds.length + ads.length ∧
      Gives (seq (eval published R (n+218)) lastText (⟨[("overflow", .tag over), ("slots", .list (slots.map nat)), ("shown", v1), ("slot_count", v2), ("capacity", v3), ("safe_slots", v4), ("page_slots", v5), ("spacing", v6), ("load", v7), ("n", v8), ("scored_posts", .list (ps.map .post)),
        ("ads", .list (ads.map .load)), ("min_posts", v9), ("load", v10), ("drops", .ref rd)], "", "slot_spread"⟩ :: D (.list ds))) (.tup [.list (feedV ps ads org B), nat o]) (D (.list ds')) := by
  have lfew : (slots.map (nat : Nat → Val X)).length = slots.length := List.length_map ..
  obtain ⟨g, G, A⟩ := assign_runs W (H.up ⟨[("overflow", .tag over), ("slots", .list (slots.map nat)), ("shown", v1), ("slot_count", v2), ("capacity", v3), ("safe_slots", v4), ("page_slots", v5), ("spacing", v6), ("load", v7), ("n", v8), ("scored_posts", .list (ps.map .post)),
        ("ads", .list (ads.map .load)), ("min_posts", v9), ("load", v10), ("drops", .ref rd)], "", "slot_spread"⟩) (ps := ps) (ads := ads) (slots := slots) (ds := ds) over free (by omega) (fun a h => by have := fits a h; omega) gaps (by omega) (by omega) (n + 16)
  simp only [Nat.add_assoc, Nat.reduceAdd] at A
  have P := plan_of G gaps few fits
  refine ⟨g.org, spots slots g.placed, g.ds, slots.length, ⟨P, spots_from G.le from_⟩, by have := G.each; simp only [spots, List.length_map, List.length_zipIdx]; omega, ?_⟩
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

/-- `tail_blends`. The slots of `spread_slots` start at `first_slot`, and `thin` adds none. -/
theorem tail_blends (W : Typed R place_) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} (l : Load) (g : Nat) (sp st lp : Val X)
    (thins : ∀ (slots : List Nat), slots.length < 2 ^ 62 → ∃ kept, List.Sublist kept slots ∧ (l.whole R = true → kept = slots) ∧
      ∀ (n : Nat) (f : Frame X) (s : St X), runText (eval published R (n+30)) "UserAdLoad" "user_load" Src.thin [loadV l sp st, .list (slots.map nat)] (f :: s) = .ok (.list (kept.map nat)) (f :: s))
    (lf : leave (loadV l sp st) = loadV l sp st) (hsp : sp.borrow = sp) (hst : st.borrow = st)
    (hg : g < 2 ^ 62) (hf : l.first < 2 ^ 62) (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (ds : List (Val X)) (free : ∀ w ∈ ds, Free w) (n : Nat) :
    ∃ org B ds' o, Late R ps ads l.first org B ∧ ds'.length + B.length = ds.length + ads.length ∧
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
    · refine ⟨_, [], ds ++ (ads.map .load).map (cutV R "AdDropReason::SpacingCap"), 0, late_none ps ads l.first, by simp, ?_⟩
      sums [min_nat, z', y]
      rw [mapM_all (g := cutV R "AdDropReason::SpacingCap") (fun v h => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; sums [H.len, cutV])]
      sums [H.len, H.hits, H.far, inStack, items_text]
      exact ⟨_, .inr rfl⟩
    · refine ⟨_, [], ds ++ (ads.map .load).map (cutV R "AdDropReason::NoEligibleNeighbours"), 0, late_none ps ads l.first, by simp, ?_⟩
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
  have T := fun over v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 => assign_tail (R := R) W H (ps := ps) (ads := ads) (slots := kept) over v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 (count := c) (by omega) (List.Pairwise.sublist sub (spread_gaps c g (min ps.length (35 - c)) l.first)) (fun a h => (spread_fits (sub.subset h)).2) (k := l.first) (fun a h => (spread_fits (sub.subset h)).1) (by omega) (by omega) (by omega) ds free n
  have lk : (kept.map (nat : Nat → Val X)).length = kept.length := List.length_map ..
  by_cases u1 : ((min cap ads.length : Nat) : Int) ≤ (c : Int)
  · sums [min_nat, hc, z', e1, ↓p3, ↓call_thin, ↓p4, lf, hsp, hst, ↓run_seq_last, u1, lk]
    exact T ..
  by_cases u2 : (kept.length : Int) < (c : Int)
  · sums [min_nat, hc, z', e1, ↓p3, ↓call_thin, ↓p4, lf, hsp, hst, ↓run_seq_last, u1, u2, lk]
    exact T ..
  · sums [min_nat, hc, z', e1, ↓p3, ↓call_thin, ↓p4, lf, hsp, hst, ↓run_seq_last, u1, u2, lk]
    exact T ..

/-- `blend_runs` -/
theorem blend_runs (W : Typed R place_) (hash : Hashes R) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) {ps : List Entry.Post} {ads : List X} (near : Near place_ ads) (l : Load) (even : l.even = false)
    (hg : ∀ g, l.spacing = some g → g < 2 ^ 62) (hf : l.first < 2 ^ 62) (hp : ps.length < 2 ^ 61) (ha : ads.length < 2 ^ 61) (ds : List (Val X)) (free : ∀ w ∈ ds, Free w) (n : Nat) :
    ∃ org B ds' o, Late R ps ads l.first org B ∧ ds'.length + B.length = ds.length + ads.length ∧
    runText (eval published R (n+220)) "" "slot_spread" Src.blend [.list (ps.map .post), .list (ads.map .load), nat 5, l.val, .ref rd] (D (.list ds)) =
      .ok (.tup [.list (feedV ps ads org B), nat o]) (D (.list ds')) := by
  by_cases c0 : ads = [] ∨ ps.length < 5
  · exact ⟨_, [], ds ++ (ads.map .load).map (cutV R "AdDropReason::TooFewPosts"), _, late_none ps ads l.first, by simp, by rw [blend_early H ps ads l ds n c0]; rfl⟩
  rw [not_or] at c0
  obtain ⟨c1, c2⟩ := c0
  have c1' : ads.isEmpty = false := by simpa using c1
  have c2' : ¬ (ps.length : Int) < 5 := by omega
  have e1 := l.leave (X := X)
  have e2 := l.fields (X := X)
  have e3 := fun v k f s => page_runs (R := R) l v k f s
  have e4 := fun sl few => thin_runs hash l sl few
  have e5 : (opt (l.spacing.map nat) : Val X).borrow = opt (l.spacing.map nat) := by cases l.spacing <;> rfl
  have e6 : (opt (l.state.map .str) : Val X).borrow = opt (l.state.map .str) := by cases l.state <;> rfl
  have T := fun g lp hg => tail_blends W H (ps := ps) (ads := ads) l g (opt (l.spacing.map nat)) (opt (l.state.map .str)) lp (by simpa only [loadV, Load.val, even] using e4) (by simpa only [loadV, Load.val, even] using e1) e5 e6 hg hf hp ha ds free (n+1)
  rw [blend_parts]
  simp only [blendParams, blendType, blendHead, Src.blend, Load.val, even] at e1 e2 e3 ⊢
  simp only [loadV] at T
  generalize opt (l.state.map .str) = b at *
  cases hs : l.spacing with
  | some g =>
    simp only [hs, opt, Option.map_some] at e1 e2 e3 T ⊢
    obtain ⟨org, B, ds', o, P, count, f, h⟩ := T g (.struct "UserAdLoad" [("keep_rate", .flt l.keep true), ("spacing", .some (nat g)), ("even_spread", .bool false), ("first_slot", nat l.first), ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", b), ("page", .none)]) (hg g hs)
    refine ⟨org, B, ds', o, P, count, ?_⟩
    rcases h with h | h <;> simp only [nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int] at h
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓h]
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓h]
  | none =>
    simp only [hs, opt, Option.map_none] at e1 e2 e3 T ⊢
    let old : Val X := .struct "UserAdLoad" [("keep_rate", .flt l.keep true), ("spacing", .none), ("even_spread", .bool false), ("first_slot", nat l.first), ("protect_first", .bool l.protect), ("seed", nat l.seed), ("state", b), ("page", .none)]
    obtain ⟨g, v, -, gb, G⟩ := spacing_runs W near (n+175) ⟨[("load", old), ("n", nat ps.length), ("scored_posts", .list (ps.map .post)), ("ads", .list (ads.map .load)), ("min_posts", .int 5 false), ("load", old), ("drops", .ref rd)], "", "slot_spread"⟩ (D (.list ds))
    simp only [old, nat, Nat.add_assoc, Nat.reduceAdd] at G
    obtain ⟨org, B, ds', o, P, count, f, h⟩ := T g old (by omega)
    refine ⟨org, B, ds', o, P, count, ?_⟩
    rcases h with h | h <;> simp only [old, nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int] at h
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓G, ↓h]
    · sums [H.len, List.length_map, List.isEmpty_map, c1', c2', ↓call_page, e1, e2, ↓e3, ↓run_seq_blend, ↓G, ↓h]

/-- `with_load` -/
theorem with_load {l : Load} {ps : List Entry.Post} {ads : List X} (F : Fair R place_ l ps ads) {rd : Ref} {m : Nat} {D : Val X → St X} (H : Hole rd m D) (n : Nat) :
    ∃ org B ds', Late R ps ads l.first org B ∧ ds'.length + B.length = ads.length ∧
    runText (eval published R (n+230)) "" "slot_spread" Src.blendWithLoad [.list (ps.map .post), .list (ads.map .load), nat 5, l.val, .ref rd] (D (.list [])) =
      .ok (.list (feedV ps ads org B)) (D (.list ds')) := by
  obtain ⟨org, B, ds', o, P, count, h⟩ := blend_runs F.typed F.hash (H.up ⟨[("first_drop", nat 0), ("scored_posts", leave (.list (ps.map .post))), ("ads", .list (ads.map .load)), ("min_posts", nat 5), ("load", l.val), ("drops", .ref rd)], "", "slot_spread"⟩)
    F.near l F.even F.gap F.first F.posts F.ads [] (by simp) (n+7)
  simp only [nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int] at h
  have e1 := l.leave (X := X)
  refine ⟨org, B, ds', P, by simpa using count, ?_⟩
  simp only [Src.blendWithLoad]
  sums [H.len, H.far, H.hits, inStack, e1, ↓h, ↓run_from, far4, Nat.zero_le]

set_option maxRecDepth 8000 in
/-- `slot_blends` -/
theorem slot_blends {l : Load} {ps : List Entry.Post} {ads : List X} (F : Fair R place_ l ps ads) (P : Parts X) (q : Query X) (vc vc' cs a b : Val X) (s : St X) (n : Nat) :
    ∃ org B ds', Late R ps ads l.first org B ∧ ds'.length + B.length = ads.length ∧
    seq (eval published R (n+250)) (selectText 8 3) (⟨pickedA ads (.struct "SlotSpreadAdsBlender" [("load", l.val)], a, b) ps.length vc' (apartA P ads vc (.list (ps.map .post)) q cs), "BlenderSelector", "selector"⟩ :: s)
     = .ok .unit (holding (afterA ps P ads (leave (.list ds')) (.struct "SlotSpreadAdsBlender" [("load", l.val)], a, b) vc vc' q cs) "BlenderSelector" s (feedV ps ads org B)) := by
  have e1 := l.leave (X := X)
  have e2 := l.look (X := X)
  simp only [selectText, statements, bodyOf, Src.select, apartA, pickedA, afterA, holding]
  generalize opt (P.push.map .load) = x
  generalize opt (P.survey.map .load) = y
  have H := hole_var [] (pickedA ads (.struct "SlotSpreadAdsBlender" [("load", l.val)], a, b) ps.length vc' [("video_carousel", vc), ("feed_survey", y), ("frames", .list (P.frames.map .frame)),
    ("push_to_home", x), ("prompts", .list (P.prompts.map .load)), ("wtf_modules", .list (P.whoToFollow.map .load)), ("ads", .list (ads.map .load)), ("posts", leave (.list (ps.map .post))), ("self", selfV), ("query", .query q), ("candidates", cs)]) "drops" "BlenderSelector" "selector" s
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.nil_append] at H
  have H := (H.up ⟨[("self", .struct "SlotSpreadAdsBlender" [("load", l.val)]), ("scored_posts", leave (.list (ps.map .post))), ("ads", .list (ads.map .load)), ("drops", .ref ⟨s.length, 17, []⟩)], "SlotSpreadAdsBlender", "ads"⟩).up
    ⟨[("self", leave (.struct "SlotSpreadAdsBlender" [("load", l.val)])), ("scored_posts", leave (.list (ps.map .post))), ("ads", .list (ads.map .load)), ("drops", .ref ⟨s.length, 17, []⟩)], "SlotSpreadAdsBlender", "slot_spread"⟩
  obtain ⟨org, B, ds', p, count, h⟩ := with_load F H (n+14)
  simp only [nat, Nat.add_assoc, Nat.reduceAdd, Int.cast_ofNat_Int, pickedA] at h
  refine ⟨org, B, ds', p, count, ?_⟩
  sums [List.length_map, e1, e2, ↓call_blend, Src.blendAds, Src.slotSpread, ↓h, ↓run_drops]

/-- `selects_ads` -/
theorem selects_ads {q : Query X} {cs : List (FeedItem X)} {l : Load} {p plan} (Q : Request R q cs place_ key l p plan) (n : Nat) (s : St X) :
    ∃ org B t, Late R (postsOf cs) (adsOf R cs) l.first org B ∧ seq (eval published R (n+250)) (bodyOf Src.select) (⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (BlenderProof.itemV R)))], "BlenderSelector", "selector"⟩ :: s) =
      .ok (.struct "SelectResult" [("selected", .list (addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B))), ("non_selected", .list (leftV key (adsOf R cs) ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) B))]) (t :: s) := by
  obtain ⟨gap, fs, A, hp⟩ := Q.world.switches
  have F := sorted_out R cs
  have few := F.few
  have K : Kinds R (modulesOf R cs p plan) := kindsA F p plan
  have room := Q.room
  have h1 := splitsA R q cs Q.known (n+210) s
  rw [F.posts, F.ads] at h1 few
  have vis : chosen R q gap fs "slot_spread" = (.struct "SlotSpreadAdsBlender" [("load", l.val)], .struct "SlotSpreadAdsBlender" [("load", l.val)], .moved) := by simp [chosen, Q.load]
  obtain ⟨org, B, ds', P, -, h6⟩ := slot_blends Q.fair (partsOf R cs) q (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) (leave (.list (cs.map (BlenderProof.itemV R))))
    (.struct "SlotSpreadAdsBlender" [("load", l.val)]) .moved s n
  have H := has_modulesA Q.world A hp (postsOf cs) (adsOf R cs) (leave (.list ds')) (.struct "SlotSpreadAdsBlender" [("load", l.val)], .struct "SlotSpreadAdsBlender" [("load", l.val)], .moved) (opt ((partsOf R cs).carousel.map .load)) (leave (.list (cs.map (BlenderProof.itemV R))))
  have isAd := F.isAd; rw [F.ads] at isAd
  have shows : ∀ v ∈ addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B), Shows R v := fun v m => by
    rcases (grows K _).mem v m with m | m
    · exact feed_shows isAd org B v m
    · exact .tidy m.1 m.2.1
  obtain ⟨t, h7⟩ := ends_with Q.named (postsOf cs) (partsOf R cs) (adsOf R cs) (leave (.list ds')) (.struct "SlotSpreadAdsBlender" [("load", l.val)], .struct "SlotSpreadAdsBlender" [("load", l.val)], .moved) (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) q
    (leave (.list (cs.map (BlenderProof.itemV R)))) shows Q.fair.posts Q.fair.ads s (n+210)
  rw [(grows K _).filter postV fun v h => h.2.2, (grows K _).filter adV fun v h => h.2.1, feed_posts P.1, feed_ads P.1] at h7
  refine ⟨org, B, t, P, ?_⟩
  have h5 := choosesA R (partsOf R cs) (adsOf R cs) A (n+210) s (opt ((partsOf R cs).carousel.map .load)) (opt ((modulesOf R cs p plan).carousel.map .load)) (.list ((postsOf cs).map .post)) (leave (.list (cs.map (BlenderProof.itemV R)))) (postsOf cs).length
  rw [vis] at h5
  rw [select_is]
  refine (run_chain _ (not_ads_only R q A (n+210) _ s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (one_carouselA R (partsOf R cs) (adsOf R cs) q _ _ (n+210) s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (countedA R _ _ _ q _ _ _ (n+210) s) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h5 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ h6 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  refine (run_chain _ (run_insertions (n := n+218) H (by have := feed_length P.1 Q.fair.posts; show _ + (partsOf R cs).prompts.length + 3 < _; omega)) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩).trans ?_
  exact h7

set_option maxRecDepth 8000 in
/-- `runs_with_ads` -/
theorem runs_with_ads {q : Query X} {cs : List (FeedItem X)} {l : Load} {p plan} (Q : Request R q cs place_ key l p plan) (n : Nat) :
    ∃ org B is, Late R (postsOf cs) (adsOf R cs) l.first org B ∧
      runSelector published R (n+260) q cs = .ok ⟨is, List.replicate ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) .post ++ (leftOver key (adsOf R cs) (shownAds (adsOf R cs) B)).map .ad⟩ ∧
      asItems R (addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B)) = some is ∧ postsOf is = shownPosts (postsOf cs) org B ∧ adsOf R is = shownAds (adsOf R cs) B := by
  have K : Kinds R (modulesOf R cs p plan) := kindsA (sorted_out R cs) p plan
  -- The plan of `selects_ads` may depend on the stack, so the stack comes first: the frame of `Selector::run`.
  let f : Frame X := ⟨[("input_count", nat (cs.map (BlenderProof.itemV R)).length), ("stats", .tag "telemetry"), ("self", selfV), ("query", .query q), ("candidates", leave (.list (cs.map (BlenderProof.itemV R)))), ("stage", .tag "PipelineStage::Selector")], "BlenderSelector", "selector"⟩
  obtain ⟨org, B, t, P, h⟩ := selects_ads Q (n+6) [f]
  have isAd : ∀ x ∈ adsOf R cs, R.kind x = "Item::Ad" := by have := (sorted_out R cs).isAd; rwa [(sorted_out R cs).ads] at this
  have shows : ∀ v ∈ addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B), Shows R v := fun v m => by
    rcases (grows K _).mem v m with m | m
    · exact feed_shows isAd org B v m
    · exact .tidy m.1 m.2.1
  obtain ⟨is, e, posts, ads⟩ := shows_items shows
  rw [(grows K _).filter postV fun v h => h.2.2, feed_posts P.1] at posts
  rw [(grows K _).filter adV fun v h => h.2.1, feed_ads P.1] at ads
  refine ⟨org, B, is, P, ?_, e, posts, ads⟩
  have lefts := left_read key (adsOf R cs) ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) B
  have made : runText (eval published R (n+260)) "BlenderSelector" "selector" Src.newBlender [] [] = .ok selfV [] := by
    simp only [Src.newBlender]
    blends [show published.function "selector" "SafeGapAdsBlender::default" = some ("safe_gap", Src.newSafeGap) from rfl, Src.newSafeGap, show published.constant "RESULT_SIZE" = some Src.resultSize from rfl, Src.resultSize,
      show published.constant "PartitionOrganicAdsBlender" = none from rfl, show published.constant "MultiRiskAdsBlender" = none from rfl, show published.constant "LeastMovementAdsBlender" = none from rfl]
    rfl
  generalize leftV key (adsOf R cs) ((postsOf cs).length - (shownPosts (postsOf cs) org B).length) B = left at h lefts
  generalize addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B) = out at h e
  have picks : runText (eval published R (n+257)) "BlenderSelector" "selector" Src.select [selfV, .query q, .list (cs.map (BlenderProof.itemV R))] [f] = .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list left)]) [f] := by
    show inFrame ⟨[("self", selfV), ("query", .query q), ("candidates", .list (cs.map (BlenderProof.itemV R)))], "BlenderSelector", "selector"⟩ (eval published R (n+257) (.blk (bodyOf Src.select))) [f] = _
    rw [run_frame, run_eval, run_blk, run_block, h]; rfl
  have called : ∀ ev e as v s, callText (X := X) ev e as v "selector" Src.select s = (do let vs ← args ev as; runText ev (typeOf v) "selector" Src.select (v :: vs) : M X (Val X)) s := fun _ _ _ _ _ => rfl
  simp only [f] at picks
  have ran : ∃ s, runText (eval published R (n+260)) "BlenderSelector" "selector" Src.selectorRun [selfV, .query q, .list (cs.map (BlenderProof.itemV R)), .tag "PipelineStage::Selector"] [] =
      .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list left)]) s := by
    apply Exists.intro
    simp only [Src.selectorRun]
    blends [↓called, ↓picks, leave_query, borrowFields, anyField, leave_free, fieldOf, ↓run_look_field, field, ↓run_look_addr, show outsideMethod "name" = true from by decide,
      show published.function "selector" "ComponentStats::begin" = none from rfl, show published.function "selector" "type_name_of_val" = none from rfl, show published.function "selector" "Span::current" = none from rfl,
      show published.method "telemetry" "finish_with_input" = none from rfl, show published.method "telemetry" "record" = none from rfl, show published.method "BlenderSelector" "name" = none from rfl, show published.method "BlenderSelector" "stat" = none from rfl, show published.method "BlenderSelector" "select" = some ("selector", Src.select) from rfl]
    rfl
  obtain ⟨s, ran⟩ := ran
  have : runM published R (n+260) q cs [] = .ok (.struct "SelectResult" [("selected", .list out), ("non_selected", .list left)]) s := by
    unfold runM; rw [run_bind, made]; exact ran
  unfold runSelector result
  rw [this]
  simp [asSelected, fieldOf, e, lefts]

/-! ## What follows for the list -/

section
variable {q : Query X} {cs : List (FeedItem X)} {l : Load} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)} (Q : Request R q cs place_ key l p plan) {n : Nat} {r : Selected X}
  (ran : runSelector published R (n+260) q cs = .ok r)
include Q ran

/-- **Each ad in the list has at least `first_slot + 1` posts before it**, for every page. -/
theorem posts_before {a c : List (Shown X)} {x : X} (e : r.items.filterMap (shownOf R) = a ++ .ad x :: c) : l.first + 1 ≤ (a.filterMap Shown.post?).length := by
  obtain ⟨org, B, is, ⟨P, low⟩, ran', made, -, -⟩ := runs_with_ads Q n
  rw [ran'] at ran
  have same := Except.ok.inj ran
  rw [← same] at e
  dsimp only at e
  have K : Kinds R (modulesOf R cs p plan) := kindsA (sorted_out R cs) p plan
  have isAd : ∀ x ∈ adsOf R cs, R.kind x = "Item::Ad" := by have := (sorted_out R cs).isAd; rwa [(sorted_out R cs).ads] at this
  have shows : ∀ v ∈ addAll (modulesOf R cs p plan) (feedV (postsOf cs) (adsOf R cs) org B), Shows R v := fun v m => by
    rcases (grows K _).mem v m with m | m
    · exact feed_shows isAd org B v m
    · exact .tidy m.1 m.2.1
  rw [shown_same shows made, (grows K _).filter shownIn fun v h => module_hidden h, shown_page] at e
  unfold pageOf at e
  split at e
  · have m : Shown.ad x ∈ (postsOf cs).map (Shown.post (X := X)) := by rw [e]; simp
    obtain ⟨p, -, h⟩ := List.mem_map.1 m; cases h
  · obtain ⟨⟨b, m, hb, -⟩, -⟩ := mix_ad_at (org.take (35 - B.length)) (fun o m => (plan_inside P).2 o (List.mem_of_mem_take m)) 0 P.places.up e
    have := low b m
    omega

/-- **A later start leaves room for fewer ads**: `first_slot + 4k ≤ 36` for `k` ads in the list. With a `first_slot` of 0 these are the nine ads of `SlotSpread`. With 4 they are eight. -/
theorem ads_after (some_ : adsOf R r.items ≠ []) : l.first + 4 * (adsOf R r.items).length ≤ 36 := by
  obtain ⟨org, B, is, ⟨P, low⟩, ran', -, -, ha⟩ := runs_with_ads Q n
  rw [ran'] at ran
  have same := Except.ok.inj ran
  have h : adsOf R r.items = shownAds (adsOf R cs) B := by rw [← same]; exact ha
  have len := shownAds_length P
  rw [h] at some_
  rw [h, len]
  have ne : B ≠ [] := fun none_ => some_ (List.length_eq_zero_iff.1 (by rw [len, none_, List.length_nil]))
  have := steps_up B (l.first + 1) P.gaps (fun b m => low b m) _ (fun b m => (P.room b m).2) ne
  have : 0 < B.length := List.length_pos_iff.2 ne
  omega
end
end SlotProof.First
