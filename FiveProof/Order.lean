import FiveProof.Select

/-! The order in which `select` takes the rivals, as places in the list of posts. -/
namespace FiveProof
open Bridge SelectorProof PageProof
open TopKProof (Request carouselOnly limit)
variable {F C : Type}

/-- `Selector::score` reads the field `score`. -/
theorem lens_scored (V : Lens F C) (L : SelectorProof.Link F) (h : L.score = SelectorOrder.scoreMeth L.fm) : Scored L V.enc fun c => TopKProof.scoreOf L.fm (V.post c) := by
  refine ⟨fun _ => rfl, fun c s => ?_⟩
  rw [h]
  show _ = Res.ok (Val.flt ((V.view c).post.score.getD _)) s
  cases e : (V.view c).post.score <;> simp [SelectorOrder.scoreMeth, rust, SelectorProof.Src.score, me, oflt, e, optV]

/-- The rivals, highest score first and ties in input order. -/
def byScore (V : Lens F C) (fm : FloatModel F) (q : Request F) (cs : List C) : List C := descending fm (fun c => TopKProof.scoreOf fm (V.post c)) (rivals V q cs)

/-- The posts at these places. -/
def at_ (cs : List C) (l : List Nat) : List C := l.filterMap (cs[·]?)

/-- The post at each place, with the place for its id. -/
def tagged (V : Lens F C) (cs : List C) : List (PageProof.Cand F) :=
  cs.zipIdx.map fun x => { V.view x.1 with post := { (V.view x.1).post with tweet_id := x.2 } }

/-- **The rivals by score are the places by score**, less the posts that are for the carousel only. -/
theorem byScore_ranks (V : Lens F C) {fm : FloatModel F} (H : FloatLaws fm) {cs : List C} (hc : Clean fm (scores (V.views cs))) (q : Request F) :
    byScore V fm q cs = at_ cs ((ranks fm (scores (V.views cs))).filter (contends q (V.views cs))) := by
  cases cs with
  | nil => simp [byScore, rivals, SelectorProof.descending, at_]
  | cons c0 cs' =>
  generalize hcs : c0 :: cs' = cs at hc ⊢
  have look : ∀ i, (tagged V cs)[i]? = cs[i]?.map fun c => { V.view c with post := { (V.view c).post with tweet_id := i } } := by
    intro i; simp only [tagged, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl
  have s : scores (tagged V cs) = scores (V.views cs) := by
    refine List.ext_getElem? fun i => ?_
    simp only [scores, List.getElem?_map, look, Option.map_map]; rfl
  have k : contends q (tagged V cs) = contends q (V.views cs) := by
    funext i; simp only [contends, look, List.getElem?_map]; cases cs[i]? <;> rfl
  have o := ordered_ranks H (cs := tagged V cs) (s ▸ hc) q
  rw [s, k] at o
  let f : TopKProof.Post F → C := fun p => (cs[p.tweet_id]?).getD c0
  have member : ∀ p ∈ (tagged V cs).map PageProof.Cand.full, ∃ (i : Nat) (c : C), cs[i]? = .some c ∧ f p = c ∧ p.score = (V.post c).score ∧ carouselOnly q p = carouselOnly q (V.post c) := by
    intro p m
    obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.mp mt
    rw [look] at e
    obtain ⟨c, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨i, c, e', by simp [f, PageProof.Cand.full, e'], rfl, rfl⟩
  have back : ((tagged V cs).map PageProof.Cand.full).map f = cs := by
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, look]
    cases e : cs[i]? with
    | none => rfl
    | some c => simp [f, PageProof.Cand.full, e]
  have r : rivals V q cs = (TopKProof.contenders q ((tagged V cs).map PageProof.Cand.full)).map f := by
    unfold rivals TopKProof.contenders
    conv => lhs; rw [← back]
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun p m => ?_
    obtain ⟨_, c, _, e, _, g⟩ := member p m
    simp only [Function.comp_def]; rw [e, g]
  unfold byScore SelectorProof.descending
  rw [r, ← List.map_mergeSort (r := desc fm (TopKProof.scoreOf fm)) (fun a ma b mb => by
    obtain ⟨_, _, _, ea, ha, _⟩ := member a (List.mem_filter.mp ma).1
    obtain ⟨_, _, _, eb, hb, _⟩ := member b (List.mem_filter.mp mb).1
    simp only [desc, TopKProof.scoreOf]; rw [ea, eb, ha, hb])]
  have o' : (TopKProof.contenders q ((tagged V cs).map PageProof.Cand.full)).mergeSort (desc fm (TopKProof.scoreOf fm)) =
    postsAt (tagged V cs) ((ranks fm (scores (V.views cs))).filter (contends q (V.views cs))) := o
  rw [o']
  unfold postsAt at_
  rw [List.map_filterMap]
  congr 1; funext i
  rw [look]
  cases e : cs[i]? with
  | none => rfl
  | some c => simp [f, PageProof.Cand.full, e]

theorem at_take (cs : List C) : ∀ (l : List Nat) (n : Nat), (∀ i ∈ l, i < cs.length) → (at_ cs l).take n = at_ cs (l.take n)
  | [], n, _ => by cases n <;> rfl
  | i :: l, 0, _ => rfl
  | i :: l, n + 1, h => by
    have := at_take cs l n fun j m => h j (by simp [m])
    unfold at_ at this ⊢
    simp only [List.filterMap_cons, List.getElem?_eq_getElem (h i (by simp)), List.take_succ_cons, this]
end FiveProof
