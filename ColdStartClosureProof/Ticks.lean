import ColdProof.Whole

/-!
Ticks of a run. `ColdProof/Semantics.lean` counts up with every reading of the clock and every draw. The lemmas of
`ColdProof/Lists.lean` and `ColdProof/Draws.lean` give some tick after a step. The ones here also say that it is
not before the tick at which the step began, and that a reading made in a step lies between the two.
-/
namespace ColdStartClosureProof
open ColdProof
open Bridge (Val)
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
variable {F : Type} (W : World F)

/-! ## Readings -/

/-- The gates that the code checks before the age. Only for a post that passes them does it read the clock. -/
def asks (p : Switches F) (c : Post F) : Bool := original c && smallAuthor p c && rightArm W p c

/-- `a` is the age that the clock gives for post `c` at some tick from `t₀` on. If the code asks the clock about this
post, that tick is also before `t₁`. For any other post no age can change the result. -/
abbrev ReadIn (p : Switches F) (c : Post F) (t₀ t₁ : Nat) (a : Option Nat) : Prop :=
  ∃ u, a = W.age u c.tweet_id ∧ t₀ ≤ u ∧ (asks W p c = true → u < t₁)

/-- Every age was read between the ticks `t₀` and `t₁`, in the sense of `ReadIn`. -/
def ClockIn (p : Switches F) (cs : List (Post F)) (t₀ t₁ : Nat) (ages : Nat → Option Nat) : Prop :=
  ∀ (i : Nat) c, cs[i]? = some c → ReadIn W p c t₀ t₁ (ages i)

theorem readIn_wide {p : Switches F} {c : Post F} {t₀ t₁ s₀ s₁ : Nat} {a : Option Nat} (x : s₀ ≤ t₀) (y : t₁ ≤ s₁)
    (h : ReadIn W p c t₀ t₁ a) : ReadIn W p c s₀ s₁ a := by
  obtain ⟨u, e, l, b⟩ := h
  exact ⟨u, e, Nat.le_trans x l, fun k => Nat.lt_of_lt_of_le (b k) y⟩

theorem clockIn_wide {p : Switches F} {cs : List (Post F)} {t₀ t₁ s₀ s₁ : Nat} {ages : Nat → Option Nat} (x : s₀ ≤ t₀)
    (y : t₁ ≤ s₁) (h : ClockIn W p cs t₀ t₁ ages) : ClockIn W p cs s₀ s₁ ages :=
  fun i c hi => readIn_wide W x y (h i c hi)

/-- Forget when the ages were read. -/
theorem clockIn_clock {p : Switches F} {cs : List (Post F)} {t₀ t₁ : Nat} {ages : Nat → Option Nat}
    (h : ClockIn W p cs t₀ t₁ ages) : Clock W cs ages := by
  intro i c hi
  obtain ⟨u, e, _, _⟩ := h i c hi
  exact ⟨u, e⟩

theorem asks_first {p : Switches F} {c : Post F} (B : (original c && smallAuthor p c) = false) : asks W p c = false := by
  simp [asks, B]
theorem asks_second {p : Switches F} {c : Post F} (K : rightArm W p c = false) : asks W p c = false := by
  simp [asks, K]

/-- A post that passes every gate is one that the code asked the clock about. -/
theorem gates_asks {p : Switches F} {langs : Option (List String)} {xs : List F} {c : Post F} {i : Nat} {age : Option Nat}
    (g : gates W p langs xs c i age = true) : asks W p c = true := by
  simp only [gates, Bool.and_eq_true] at g
  simp only [asks, Bool.and_eq_true]
  exact g.1.1.1.1

/-- Replace the result of a run by an equal one. -/
theorem carry {Q : Ans F → Prop} {a b : Ans F} (h : Q b) (e : a = b) : Q a := by rw [e]; exact h

/-! ## One effect for each element -/

private theorem keyed {β A : Type} (key : β → Nat) (v : β) (l : List β) (hn : ((v :: l).map key).Nodup) (a : A) (g : Nat → A) :
    ∃ g' : Nat → A, g' (key v) = a ∧ ∀ w ∈ l, g' (key w) = g (key w) := by
  refine ⟨fun k => if k = key v then a else g k, by simp, fun w hw => ?_⟩
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
  simp [hn.1 w hw]

/-- `ColdProof.filter_run` with ticks. `R t₀ t₁ v a` says that `v` got `a` from outside between two ticks. -/
theorem filter_in {β A : Type} [Inhabited A] (key : β → Nat) (f : Fun F) (e : β → Val F) (p : β → A → Bool)
    (R : Nat → Nat → β → A → Prop) (wide : ∀ a b a' b' v x, a' ≤ a → b ≤ b' → R a b v x → R a' b' v x)
    (s : Env F) (l : List β) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', t ≤ t' ∧ R t t' v a ∧ f [e v] s t = .ok (.bool (p v a)) s t') (t : Nat) :
    ∃ (g : Nat → A) (t' : Nat), t ≤ t' ∧ (∀ v ∈ l, R t t' v (g (key v))) ∧
      filterF f (l.map e) s t = .ok ((l.filter fun v => p v (g (key v))).map e) s t' := by
  induction l generalizing t with
  | nil => exact ⟨fun _ => default, t, Nat.le_refl t, by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨a, t1, le1, ra, h1⟩ := step v (by simp) t
    obtain ⟨g, t2, le2, rg, h2⟩ := ih (by simp at hn; exact hn.2) (fun w hw => step w (by simp [hw])) t1
    obtain ⟨g', ga, gs⟩ := keyed key v l hn a g
    refine ⟨g', t2, Nat.le_trans le1 le2, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [ga]; exact wide _ _ _ _ _ _ (Nat.le_refl t) le2 ra
      · rw [gs w hw]; exact wide _ _ _ _ _ _ le1 (Nat.le_refl t2) (rg w hw)
    · have c : l.filter (fun v => p v (g' (key v))) = l.filter fun v => p v (g (key v)) :=
        List.filter_congr fun w hw => by rw [gs w hw]
      simp only [List.map_cons, filterF, h1, cold, h2, List.filter_cons, ga, c]
      cases p v a <;> simp

/-- `ColdProof.map_run`, and the tick does not go down. -/
theorem map_up {β A : Type} [Inhabited A] (key : β → Nat) (f : Fun F) (e : β → Val F) (r : β → A → Val F)
    (R : β → A → Prop) (s : Env F) (l : List β) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', t ≤ t' ∧ R v a ∧ f [e v] s t = .ok (r v a) s t') (t : Nat) :
    ∃ (g : Nat → A) (t' : Nat), t ≤ t' ∧ (∀ v ∈ l, R v (g (key v))) ∧
      mapF f (l.map e) s t = .ok (l.map fun v => r v (g (key v))) s t' := by
  induction l generalizing t with
  | nil => exact ⟨fun _ => default, t, Nat.le_refl t, by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨a, t1, le1, ra, h1⟩ := step v (by simp) t
    obtain ⟨g, t2, le2, rg, h2⟩ := ih (by simp at hn; exact hn.2) (fun w hw => step w (by simp [hw])) t1
    obtain ⟨g', ga, gs⟩ := keyed key v l hn a g
    refine ⟨g', t2, Nat.le_trans le1 le2, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [ga]; exact ra
      · rw [gs w hw]; exact rg w hw
    · have c : l.map (fun v => r v (g' (key v))) = l.map fun v => r v (g (key v)) :=
        List.map_congr_left fun w hw => by rw [gs w hw]
      simp [mapF, h1, cold, h2, ga, c]

/-- `filter_in` and `map_up` about a named result. -/
theorem filter_in_eq {β A : Type} [Inhabited A] {f : Fun F} {e : β → Val F} {l : List β} {s : Env F} {t : Nat} {m}
    (hm : filterF f (l.map e) s t = m) (key : β → Nat) (p : β → A → Bool) (R : Nat → Nat → β → A → Prop)
    (wide : ∀ a b a' b' v x, a' ≤ a → b ≤ b' → R a b v x → R a' b' v x) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', t ≤ t' ∧ R t t' v a ∧ f [e v] s t = .ok (.bool (p v a)) s t') :
    ∃ (g : Nat → A) (t' : Nat), t ≤ t' ∧ (∀ v ∈ l, R t t' v (g (key v))) ∧
      m = .ok ((l.filter fun v => p v (g (key v))).map e) s t' := by
  subst hm
  exact filter_in key f e p R wide s l hn step t
theorem map_up_eq {β A : Type} [Inhabited A] {f : Fun F} {e : β → Val F} {l : List β} {s : Env F} {t : Nat} {m}
    (hm : mapF f (l.map e) s t = m) (key : β → Nat) (r : β → A → Val F) (R : β → A → Prop) (hn : (l.map key).Nodup)
    (step : ∀ v ∈ l, ∀ t, ∃ a t', t ≤ t' ∧ R v a ∧ f [e v] s t = .ok (r v a) s t') :
    ∃ (g : Nat → A) (t' : Nat), t ≤ t' ∧ (∀ v ∈ l, R v (g (key v))) ∧
      m = .ok (l.map fun v => r v (g (key v))) s t' := by
  subst hm
  exact map_up key f e r R s l hn step t

/-! ## The draws -/

/-- The parsed `sample_reward` draws once or not at all. -/
theorem reward_up (p : Switches F) (c : Post F) (t : Nat) :
    ∃ t', t ≤ t' ∧ rewardFn W [c.enc, .flt p.alpha0, .flt p.beta0, .flt p.scale, rngV] t = .ok (.flt (reward W p c t)) t' := by
  have m : ∀ x : Int, max x 0 = max 0 x := fun x => by omega
  unfold reward posterior
  cases v : c.view_count_on_home <;> cases f : c.fav_count <;>
  · simp only [Option.getD]
    split <;> rename_i b <;> simp only [rewardFn, cold, Src.sampleReward, Post.enc, v, f] <;>
      simp [cold, zero, m] at b ⊢ <;> simp [cold, b, enclose]

/-- The parsed `pick_thompson`, for any property `Q` of its result. Each step is that of `ColdProof.thompson_run`. -/
theorem thompson_to (h : Total W.fm) (p : Switches F) (cs : List (Post F)) (xs : List F) (e : List Nat)
    (hn : e.Nodup) (he : ∀ i ∈ e, i < xs.length) (hc : cs.length = xs.length) (hp : p.thompson = true) (t : Nat)
    (Q : Ans F → Prop)
    (hQ : ∀ (draw : Nat → F) (t' : Nat), t ≤ t' → (∀ i ∈ e, ∃ c t0, cs[i]? = some c ∧ draw i = reward W p c t0) →
      Q (.ok (optV usz (pick W p xs draw e)) t')) :
    Q (thompsonFn W [.list (e.map usz), .list (cs.map Post.enc), flts xs, .flt p.alpha0, .flt p.beta0, .flt p.scale,
        usz p.topK, rngV] t) := by
  have pr := pick_run W xs e he
  cases e with
  | nil =>
    refine carry (Q := Q) (hQ (fun _ => zero W) t (Nat.le_refl t) (by simp)) ?_
    simp only [thompsonFn, cold, Src.pickThompson, pick]
    simp [cold, best]
  | cons i0 is =>
    generalize hE : i0 :: is = E at *
    have ne : E.map (usz (F := F)) = usz i0 :: is.map usz := by rw [← hE]; rfl
    have ne : E.map (usz (F := F)) = .int .usize (i0 : Int) :: is.map usz := ne
    have pr' : ∀ t, pickFn W [.list (.int .usize (i0 : Int) :: is.map usz), flts xs] t = .ok (optV usz (best W xs E)) t :=
      fun t => by rw [← ne]; exact pr t
    by_cases g : (p.topK == 0 || W.fm.le p.alpha0 (zero W) || W.fm.le p.beta0 (zero W)) = true
    · have c0 : Post F := cs[i0]'(by have := he i0 (by simp [← hE]); omega)
      refine carry (Q := Q) (hQ (fun i => reward W p (cs[i]?.getD c0) 0) t (Nat.le_refl t) ?_) ?_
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
      obtain ⟨g, t', up, hg, rfl⟩ := map_up_eq hm id (fun i d => .tup [usz i, .flt d])
        (fun i d => ∃ c t0, cs[i]? = some c ∧ d = reward W p c t0) (by simpa using hn) (by
          intro i hi t
          have hx := he i hi
          have hc' : i < cs.length := by omega
          obtain ⟨t', up, hr⟩ := reward_up W p cs[i] t
          simp only [cold] at hr
          exact ⟨reward W p cs[i] t, t', up, ⟨cs[i], t, by simp [hc'], rfl⟩, by simp [enclose, cold, hc', hr]⟩)
      simp only [id] at hg
      refine carry (Q := Q) (hQ g t' up hg) ?_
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
        | nil => simp [cold, best]
        | cons i V =>
          simp [cold]
          rw [show Val.int .usize (i : Int) = usz (F := F) i from rfl, maxBy_enc usz (byScore W xs)]
          · simp [cold, best]
          · intro a ha b hb
            simp [cmpOf, enclose, cold, flts, nth_get W xs a (memT' a ha), nth_get W xs b (memT' b hb), byScore,
              compare_cast, then_ordV, toOrd_ordV]
      · intro a _ b _
        simp [cmpOf, enclose, cold, byDraw, compare_cast, then_ordV, toOrd_ordV]

/-- `ColdProof.thompson_run`, and the tick does not go down. -/
theorem thompson_up (h : Total W.fm) (p : Switches F) (cs : List (Post F)) (xs : List F) (e : List Nat)
    (hn : e.Nodup) (he : ∀ i ∈ e, i < xs.length) (hc : cs.length = xs.length) (hp : p.thompson = true) (t : Nat) :
    ∃ (draw : Nat → F) (t' : Nat), t ≤ t' ∧ (∀ i ∈ e, ∃ c t0, cs[i]? = some c ∧ draw i = reward W p c t0) ∧
      thompsonFn W [.list (e.map usz), .list (cs.map Post.enc), flts xs, .flt p.alpha0, .flt p.beta0, .flt p.scale,
        usz p.topK, rngV] t = .ok (optV usz (pick W p xs draw e)) t' :=
  thompson_to W h p cs xs e hn he hc hp t
    (fun a => ∃ (draw : Nat → F) (t' : Nat), t ≤ t' ∧ (∀ i ∈ e, ∃ c t0, cs[i]? = some c ∧ draw i = reward W p c t0) ∧
      a = .ok (optV usz (pick W p xs draw e)) t')
    fun draw t' up d => ⟨draw, t', up, d, rfl⟩
end ColdStartClosureProof
