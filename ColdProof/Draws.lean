import ColdProof.Places

/-! `sample_reward`, `pick_thompson` and `author_corpus`, run from source. -/
namespace ColdProof
open Bridge (Val FloatModel)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-- The draw for a post at tick `t`: a Beta sample, or `0.5` where `Beta::new` fails. -/
def reward (p : Switches F) (c : Post F) (t : Nat) : F :=
  let b := posterior W p c
  if W.betaOk b.1 b.2 then W.beta t b.1 b.2 else W.fm.lit 5 1

theorem reward_run (p : Switches F) (c : Post F) (t : Nat) :
    ∃ t', rewardFn W [c.enc, .flt p.alpha0, .flt p.beta0, .flt p.scale, rngV] t = .ok (.flt (reward W p c t)) t' := by
  have m : ∀ x : Int, max x 0 = max 0 x := fun x => by omega
  unfold reward posterior
  cases v : c.view_count_on_home <;> cases f : c.fav_count <;>
  · simp only [Option.getD]
    split <;> rename_i b <;> simp only [rewardFn, cold, Src.sampleReward, Post.enc, v, f] <;>
      simp [cold, zero, m] at b ⊢ <;> simp [cold, b, enclose]

/-- What `pick_thompson` chooses with `draw i` for post `i`. -/
theorem thompson_run (h : Total W.fm) (p : Switches F) (cs : List (Post F)) (xs : List F) (e : List Nat)
    (hn : e.Nodup) (he : ∀ i ∈ e, i < xs.length) (hc : cs.length = xs.length) (hp : p.thompson = true) (t : Nat) :
    ∃ (draw : Nat → F) (t' : Nat), (∀ i ∈ e, ∃ c t0, cs[i]? = some c ∧ draw i = reward W p c t0) ∧
      thompsonFn W [.list (e.map usz), .list (cs.map Post.enc), flts xs, .flt p.alpha0, .flt p.beta0, .flt p.scale,
        usz p.topK, rngV] t = .ok (optV usz (pick W p xs draw e)) t' := by
  have pr := pick_run W xs e he
  cases e with
  | nil =>
    refine ⟨fun _ => zero W, t, by simp, ?_⟩
    simp only [thompsonFn, cold, Src.pickThompson, pick]
    simp [cold, best]
  | cons i0 is =>
    generalize hE : i0 :: is = E at *
    have ne : E.map (usz (F := F)) = usz i0 :: is.map usz := by rw [← hE]; rfl
    have ne : E.map (usz (F := F)) = .int .usize (i0 : Int) :: is.map usz := ne
    have pr' : ∀ t, pickFn W [.list (.int .usize (i0 : Int) :: is.map usz), flts xs] t = .ok (optV usz (best W xs E)) t :=
      fun t => by rw [← ne]; exact pr t
    by_cases g : (p.topK == 0 || W.fm.le p.alpha0 (zero W) || W.fm.le p.beta0 (zero W)) = true
    · obtain ⟨c0, t0⟩ : ∃ _ : Post F, True := by
        have := he i0 (by simp [← hE])
        exact ⟨cs[i0]'(by omega), trivial⟩
      refine ⟨fun i => reward W p (cs[i]?.getD c0) 0, t, ?_, ?_⟩
      · intro i hi
        have := he i hi
        exact ⟨cs[i]'(by omega), 0, by simp [show i < cs.length by omega], by simp [show i < cs.length by omega]⟩
      · have q : pick W p xs (fun i => reward W p (cs[i]?.getD c0) 0) E = best W xs E := by
          simp only [pick, g, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
        rw [q]
        simp only [thompsonFn, cold, Src.pickThompson]
        by_cases k : p.topK = 0
        · simp [cold, ne, k, pr']
        · cases a : W.fm.le p.alpha0 (W.fm.lit 0 1) <;> cases b : W.fm.le p.beta0 (W.fm.lit 0 1) <;>
            simp [zero, k, a, b] at g <;> simp [cold, ne, k, a, b, pr']
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zero] at g
      obtain ⟨⟨k, a⟩, b⟩ := g
      have k : p.topK ≠ 0 := by simpa using k
      simp only [thompsonFn, cold, Src.pickThompson]
      simp [cold, ne, k, a, b]
      rw [← ne]
      have : Inhabited F := ⟨zero W⟩
      generalize hm : mapF _ (E.map usz) _ _ = m
      obtain ⟨g, t', hg, rfl⟩ := map_eq hm id (fun i d => .tup [usz i, .flt d])
        (fun i d => ∃ c t0, cs[i]? = some c ∧ d = reward W p c t0) (by simpa using hn) (by
          intro i hi t
          have hx := he i hi
          have hc' : i < cs.length := by omega
          obtain ⟨t', hr⟩ := reward_run W p cs[i] t
          simp only [cold] at hr
          exact ⟨reward W p cs[i] t, t', ⟨cs[i], t, by simp [hc'], rfl⟩, by simp [enclose, cold, hc', hr]⟩)
      simp only [id] at hg
      refine ⟨g, fun i hi => ?_, ?_⟩
      · obtain ⟨c, t0, x, y⟩ := hg i hi
        exact ⟨c, x, t0, y⟩
      simp [cold]
      rw [show E.map (fun v : Nat => Val.tup [.int .usize (v : Int), .flt (g v)]) = E.map (fun v : Nat => .tup [usz v, .flt (g v)]) from rfl,
        sortV_enc (fun i => Val.tup [usz i, .flt (g i)]) (byDraw W g) _ _ _ (byDraw_pre W h g)]
      · have q : pick W p xs g E = best W xs ((E.mergeSort fun i j => byDraw W g i j != .gt).take p.topK) := by
          have k' : (p.topK == 0) = false := by simpa using k
          simp only [pick, zero, hp, a, b, k', Bool.or_false, Bool.not_false, Bool.and_true, ite_true]
        have memT : ∀ i ∈ E.mergeSort fun i j => byDraw W g i j != .gt, i < xs.length :=
          fun i hi => he i ((List.mergeSort_perm _ _).mem_iff.mp hi)
        rw [q]
        generalize E.mergeSort (fun i j => byDraw W g i j != .gt) = T at memT ⊢
        have cut : min (p.topK : Int) (T.length : Int) = ((min p.topK T.length : Nat) : Int) := by omega
        have memT' : ∀ i ∈ T.take p.topK, i < xs.length := fun i hi => memT i (List.mem_of_mem_take hi)
        simp [cold, cut, Nat.min_le_right]
        rw [← List.map_take, ← List.take_eq_take_min]
        generalize T.take p.topK = V at memT' ⊢
        rw [map_pure _ _ (usz (F := F)) _ _ _ (by intro i _; simp [enclose, cold])]
        cases V with
        | nil => exact ⟨t', by simp [cold, best]⟩
        | cons i V =>
          refine ⟨t', ?_⟩
          simp [cold]
          rw [show Val.int .usize (i : Int) = usz (F := F) i from rfl, maxBy_enc usz (byScore W xs)]
          · simp [cold, best]
          · intro a ha b hb
            simp [cmpOf, enclose, cold, flts, nth_get W xs a (memT' a ha), nth_get W xs b (memT' b hb), byScore,
              compare_cast, then_ordV, toOrd_ordV]
      · intro a _ b _
        simp [cmpOf, enclose, cold, byDraw, compare_cast, then_ordV, toOrd_ordV]

/-- The hash map after the authors `ks` were looked up. -/
def book (ks : List Nat) : List (Val F × Val F) := ks.map fun a : Nat => (.int .u64 (a : Int), (corpusOf W a).enc)

theorem book_get (ks : List Nat) (k : Nat) :
    mapGet (.int .u64 (k : Int)) (book W ks) = some (if k ∈ ks then some (corpusOf W k).enc else none) := by
  induction ks with
  | nil => simp [book, ScoringInputs.mapGet]
  | cons a ks h =>
    unfold book at h ⊢
    by_cases e : a = k
    · simp [ScoringInputs.mapGet, e]
    · have e' : ¬ k = a := fun x => e x.symm
      have e'' : ¬ (a : Int) = k := by omega
      simp only [List.map_cons, ScoringInputs.mapGet, e'', ite_false, h, List.mem_cons, e', false_or]

/-- Every post gets the group of its author. The hash map only saves lookups. -/
theorem corpus_run (cs : List (Post F)) (t : Nat) :
    corpusFn W [.ctor "AuthorRules" [], .list (cs.map Post.enc)] t =
      .ok (.list (cs.map fun c => (corpusOf W c.author_id).enc)) t := by
  simp only [corpusFn, cold, Src.authorCorpus]
  simp [cold]
  have go : ∀ (f : Fun F) (rest : Env F), (∀ (c : Post F) ks, ∃ ks', f [c.enc] (("by_author", .map (book W ks)) :: rest) t =
      .ok (corpusOf W c.author_id).enc (("by_author", .map (book W ks')) :: rest) t) → ∀ (l : List (Post F)) ks, ∃ ks',
      mapF f (l.map Post.enc) (("by_author", .map (book W ks)) :: rest) t =
        .ok (l.map fun c => (corpusOf W c.author_id).enc) (("by_author", .map (book W ks')) :: rest) t := by
    intro f rest hf l
    induction l with
    | nil => exact fun ks => ⟨ks, rfl⟩
    | cons c l ih =>
      intro ks
      obtain ⟨k1, h1⟩ := hf c ks
      obtain ⟨k2, h2⟩ := ih k1
      exact ⟨k2, by simp [mapF, h1, cold, h2]⟩
  have go' : ∀ (f : Fun F) (rest : Env F) m, mapF f (cs.map Post.enc) (("by_author", .map []) :: rest) t = m →
      (∀ (c : Post F) ks, ∃ ks', f [c.enc] (("by_author", .map (book W ks)) :: rest) t =
      .ok (corpusOf W c.author_id).enc (("by_author", .map (book W ks')) :: rest) t) → ∃ ks',
        m = .ok (cs.map fun c => (corpusOf W c.author_id).enc) (("by_author", .map (book W ks')) :: rest) t :=
    fun f rest m hm hf => hm ▸ go f rest hf cs []
  generalize hm : mapF _ (cs.map Post.enc) _ _ = m
  obtain ⟨ks, rfl⟩ := go' _ _ _ hm (by
    intro c ks
    have g := book_get W ks c.author_id
    by_cases m : c.author_id ∈ ks
    · refine ⟨ks, ?_⟩
      simp only [m, ite_true] at g
      simp [enclose, cold, Post.enc, g]
    · refine ⟨ks ++ [c.author_id], ?_⟩
      simp only [m, ite_false] at g
      simp [enclose, cold, Post.enc, g]
      unfold corpusOf
      cases a : W.rules "AuthorIsTreatment" c.author_id <;> cases b : W.rules "AuthorIsControl" c.author_id <;>
        simp [cold, a, b, book, corpusOf])
  simp [cold]
end ColdProof
