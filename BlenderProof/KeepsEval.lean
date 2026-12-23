import BlenderProof.KeepsStep

/-! **Every run keeps posts**, with any texts, any outside world and any fuel: `eval_keeps`. -/
namespace BlenderProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} {w : Entry.Post → Nat} {α β : Type}

section
variable [Holds α] [Holds β] {n : Nat}
/-- A step that spends nothing. -/
theorem spend0 {m : M X α} {f : α → M X β} (h : Keeps w 0 m) (hf : ∀ a, Keeps w (weight w a + n) (f a)) : Keeps w n (m >>= f) := h.then hf
theorem spend {k} {m : M X α} {f : α → M X β} (h : Keeps w k m) (hk : k ≤ n) (hf : ∀ a, Keeps w (weight w a + (n - k)) (f a)) : Keeps w n (m >>= f) := h.bind hk hf
theorem Keeps.any {m : M X α} (h : Keeps w 0 m) : Keeps w n m := h.more (Nat.zero_le _)
end

theorem lifted {r : Res (Val X)} {k n} (h : Fits w k r) (hk : k ≤ n) : Keeps w n (lift r : M X (Val X)) := keeps_lift (h.more hk)

section
variable (T : Texts) (R : Reads X) {ev : Rs → M X (Val X)} (hev : ∀ e, Keeps w 0 (ev e))
include hev

theorem keeps_runText (type file : String) (f : Rs) (vs : List (Val X)) : Keeps w (weighs w vs) (runText ev type file f vs) := by
  unfold runText; split
  · rename_i ps _ b
    have h := params_fits (w := w) ps vs
    split
    · rename_i env he; rw [he] at h
      exact (keeps_frame (f := ⟨env, type, file⟩) (hev b)).more h
    · exact keeps_fails
  · exact keeps_fails

theorem keeps_callFn (f : String) (vs : List (Val X)) : Keeps w (weighs w vs) (callFn T R ev f vs) := by
  unfold callFn
  refine spend0 keeps_here fun h => ?_
  dsimp only; split
  · exact (keeps_runText hev _ _ _ _).more (by enough)
  · exact lifted (function_fits _ _ _) (Nat.zero_le _)

theorem keeps_applyTo (f : Val X) : KeepsFun w (applyTo T R ev f) := by
  intro vs; unfold applyTo; split
  · refine spend (keeps_lift (binds_fits _ vs)) (Nat.le_refl _) fun a => ?_
    split
    · exact (keeps_closure (hev _)).more (by enough)
    · exact keeps_fails
  · apply keeps_ite
    · split
      · exact keeps_pure (by simp)
      · exact keeps_fails
    · exact keeps_callFn T R hev _ _
  · exact keeps_fails

theorem keeps_place (e : Rs) : Keeps w 0 (place ev e) := by
  induction e with
  | var x =>
    refine spend0 (keeps_variable x) fun a => ?_
    split
    · exact keeps_pure (by simp)
    · exact keeps_pure (by simp)
    · exact keeps_fails
  | deref e ih => exact ih
  | field e f ih => exact spend0 ih fun r => keeps_pure (by simp)
  | index e i ih =>
    refine spend0 ih fun r => spend0 (hev i) fun v => ?_
    split
    · exact keeps_pure (by simp)
    · exact keeps_fails
  | _ => exact keeps_fails

omit hev in
theorem keeps_through (f : String) (v : Val X) : Keeps w (v.weigh w) (through R f v) := by
  unfold through
  split
  · next r =>
    have h : Keeps w 0 (do let v ← lookAt r; let u ← lift (field R f v); pure u.borrow : M X (Val X)) :=
      spend0 (keeps_lookAt r) fun v => spend (keeps_lift (field_fits R f v)) (by simp) fun a => keeps_pure (by simp)
    exact h.more (by simp)
  · exact keeps_lift (field_fits R f _)

theorem keeps_look (e : Rs) : Keeps w 0 (look R ev e) := by
  induction e with
  | var x =>
    refine spend0 (keeps_variable x) fun a => ?_
    split
    · exact (keeps_lookAt _).any
    · exact keeps_pure (by simp)
    · exact spend0 (hev _) fun v => keeps_pure (by simp)
  | deref e ih => exact ih
  | addr e ih => exact ih
  | field e f ih => exact spend0 ih fun v => (spend (keeps_lift (field_fits R f v)) (by simp) fun a => keeps_pure (by simp))
  | index e i ih => exact spend0 ih fun v => spend0 (hev i) fun i => (spend (keeps_lift (index_fits v i)) (by enough) fun a => keeps_pure (by simp))
  | _ => exact spend0 (hev _) fun v => keeps_pure (by simp)

theorem keeps_pointer (e : Rs) : Keeps w 0 (pointer ev e) := by
  unfold pointer; apply keeps_ite
  · exact keeps_place hev e
  · refine spend0 (hev e) fun v => spend (keeps_push _) (by simp) fun _ => spend0 (keeps_variable _) fun a => ?_
    split
    · exact keeps_pure (by simp)
    · exact keeps_fails

theorem keeps_args (e : Rs) : Keeps w 0 (args ev e) := by
  induction e with
  | nil => exact keeps_pure (by simp)
  | cons e r _ ih => exact spend0 (hev e) fun v => spend0 ih fun vs => keeps_pure (by enough)
  | _ => exact keeps_fails

theorem keeps_inits (e : Rs) : Keeps w 0 (inits ev e) := by
  induction e with
  | nil => exact keeps_pure (by simp)
  | cons e r _ ih => cases e with
    | init f e => exact spend0 (hev e) fun v => spend0 ih fun vs => keeps_pure (by enough)
    | _ => exact keeps_fails
  | _ => exact keeps_fails

theorem keeps_seq (e : Rs) : Keeps w 0 (seq ev e) := by
  induction e with
  | nil => exact keeps_pure (by simp)
  | cons e r _ ih =>
    unfold seq; split
    · simp_all
    · rename_i h; cases h; exact hev _
    · rename_i h; cases h; exact spend0 (hev _) fun v => ih.any
    · exact keeps_fails
  | _ => exact keeps_fails

theorem keeps_arms (as : Rs) (v : Val X) : Keeps w (v.weigh w) (arms ev as v) := by
  induction as with
  | cons a r _ ih =>
    cases a with
    | arm p g b =>
      refine spend0 (keeps_lift ((bind_fits (w := w) p v.borrow).more (k := 0) (by simp))) fun a => ?_
      split
      · exact ih.more (by simp)
      · rename_i e
        have rest : ∀ yes : Bool, Keeps w (v.weigh w) (if yes then do
              match ← lift (bindPat p v) with
              | .some e => inBlock do push e; ev b
              | .none => stuck
            else arms ev r v) := by
          intro yes; apply keeps_ite
          · refine spend (keeps_lift (bind_fits p v)) (Nat.le_refl _) fun a => ?_
            split
            · exact (keeps_block (spend (keeps_push _) (Nat.le_refl _) fun _ => (hev _).any)).more (by enough)
            · exact keeps_fails
          · exact ih
        dsimp only; apply keeps_ite
        · exact spend0 (keeps_pure (a := true) (k := 0) (by simp)) fun yes => (rest yes).more (by enough)
        · refine spend (k := weighFields w e) (keeps_block (spend (keeps_push e) (Nat.le_refl _) fun _ => (hev g).any.bind (Nat.le_refl _) fun a => keeps_truth))
            (by enough) fun yes => (rest yes).more (by enough)
    | _ => exact keeps_fails
  | _ => exact keeps_fails

theorem keeps_writeWith (m : String) (r : Ref) (f : Val X) : Keeps w 0 (writeWith T R ev m r f) := by
  have hf := keeps_applyTo (w := w) T R hev f
  unfold writeWith
  refine spend0 (keeps_take r) fun v => ?_
  split
  · rename_i l
    repeat' apply keeps_ite
    · exact spend (keeps_sortBy hf [] l) (by simp) fun l => spend (keeps_put _ _) (by enough) fun _ => keeps_pure (by simp)
    · exact spend (keeps_sortByKey hf l) (by simp) fun l => spend (keeps_put _ _) (by enough) fun _ => keeps_pure (by simp)
    · exact spend (keeps_split hf l) (by simp) fun l => spend (keeps_put _ _) (by enough) fun _ => keeps_pure (by simp)
    · exact keeps_fails
  · apply keeps_ite
    · exact spend (keeps_put _ _) (by simp) fun _ => keeps_pure (by simp)
    · exact keeps_fails
  · apply keeps_ite
    · exact spend0 (hf.seen (by simp)) fun v => spend (keeps_put _ _) (by enough) fun _ => keeps_pure (by simp)
    · exact keeps_fails
  · exact keeps_fails

theorem keeps_receiver (m : String) (e : Rs) : Keeps w 0 (receiver R ev m e) := by
  unfold receiver; exact keeps_ite (keeps_look R hev e) (hev e)

omit hev in
theorem weighs_pointers (r : Ref) (n : Nat) : weighs w (pointers r n : List (Val X)) = 0 := weighs_zero w (by simp [pointers])

omit hev in
theorem lastFn_weigh {vs : List (Val X)} {p} (h : lastFn vs = some p) : weighs w p.1 + p.2.weigh w ≤ weighs w vs := by
  unfold lastFn at h; split at h <;> simp at h <;> subst h <;> simp

theorem keeps_callText (e as : Rs) (v : Val X) (file : String) (text : Rs) : Keeps w (v.weigh w) (callText ev e as v file text) := by
  have last : ∀ s : Val X, Keeps w (s.weigh w) (do let vs ← args ev as; runText ev (typeOf v) file text (s :: vs)) := fun s =>
    spend0 (keeps_args hev as) fun vs => (keeps_runText hev _ _ _ _).more (by enough)
  unfold callText
  dsimp only; split
  · exact spend0 (spend0 (n := 0) (keeps_place hev e) fun r => keeps_pure (by simp)) fun s => (last s).more (by enough)
  · exact (last v).more (Nat.le_refl _)
  · exact spend0 (hev e) fun s => (last s).more (by enough)

theorem keeps_callOn (e : Rs) (m : String) (as : Rs) : Keeps w 0 (callOn T R ev e m as) := by
  refine spend0 (keeps_receiver R hev m e) fun v => spend0 (keeps_args hev as) fun vs => ?_
  apply keeps_ite
  · split
    · rename_i h; have := lastFn_weigh (w := w) h; dsimp only at this
      exact (keeps_higher (keeps_applyTo T R hev _) m v _).more (by enough)
    · exact keeps_fails
  · split
    · exact (keeps_runText hev _ _ _ _).more (by enough)
    · exact lifted (method_fits R m v vs) (by enough)

theorem keeps_callMethod (e : Rs) (m : String) (as : Rs) : Keeps w 0 (callMethod T R ev e m as) := by
  have ha := keeps_args hev as
  have hp := keeps_place hev e
  unfold callMethod
  refine keeps_ite ?_ (keeps_ite ?_ (keeps_ite ?_ (keeps_ite ?_ (keeps_ite ?_ (keeps_ite ?_ (keeps_callOn T R hev e m as))))))
  · exact spend0 ha fun _ => keeps_pure (by simp)
  · refine spend0 hp fun r => spend0 (keeps_lookAt r) fun v => ?_
    split
    · exact keeps_pure (by simp [weighs_pointers])
    · exact keeps_fails
  · refine spend0 hp fun r => spend0 ha fun vs => spend0 (keeps_lookAt r) fun v => ?_
    split
    · refine keeps_pure ?_; split <;> simp
    · exact keeps_fails
  · refine spend0 (keeps_pointer hev e) fun r => spend0 ha fun vs => spend0 (keeps_take r) fun v => ?_
    exact spend (keeps_lift (write_fits m v vs)) (by enough) fun p => spend (keeps_put _ _) (by enough) fun _ => keeps_pure (by enough)
  · refine spend0 (keeps_pointer hev e) fun r => spend0 ha fun vs => ?_
    split
    · exact (keeps_writeWith T R hev m r _).any
    · exact keeps_fails
  · refine spend0 (keeps_look R hev e) fun v => ?_
    split
    · exact (keeps_callText hev e as v _ _).more (by simp)
    · exact (keeps_callOn T R hev e m as).any

theorem keeps_constant (p : String) : Keeps w 0 (constant T R ev p) := by
  unfold constant
  refine spend0 keeps_here fun h => ?_
  repeat' apply keeps_ite
  · exact keeps_pure (by simp)
  · exact keeps_pure (by simp)
  · split
    · refine spend0 (hev _) fun v => ?_
      apply keeps_ite
      · exact lifted (cast_fits R _ v) (Nat.zero_le _)
      · exact keeps_pure (by enough)
    · exact (hev _).any
    · exact keeps_fails
    · exact keeps_pure (by simp)

omit hev in
theorem weighs_others (vs : List (String × Val X)) (v : Val X) : weighFields w (others vs v) ≤ v.weigh w := by
  unfold others; split
  · simpa using weighFields_filter w _ _
  · simp

theorem step_keeps (e : Rs) : Keeps w 0 (step T R ev e) := by
  fun_cases step T R ev e
  case case1 => exact keeps_pure (by simp)
  case case2 => exact keeps_pure (by simp)
  case case3 => exact keeps_pure (by simp)
  case case4 => exact keeps_pure (by simp)
  case case5 => exact spend0 (keeps_args hev _) fun vs => keeps_pure (by split <;> simp)
  case case6 => exact spend0 (keeps_args hev _) fun vs => keeps_pure (by simp)
  case case7 =>
    refine spend0 (hev _) fun v => spend (keeps_lift (copy_fits v)) (by simp) fun v => spend0 (hev _) fun n => ?_
    split
    · exact keeps_pure (by simp only [weight_val, Val.weigh, weighs_map_borrow]; omega)
    · exact keeps_fails
  case case8 =>
    refine spend0 (keeps_variable _) fun a => ?_
    split
    · exact (keeps_take _).any
    · exact keeps_pure (by simp)
    · exact keeps_pure (by simp)
  case case9 => exact keeps_constant T R hev _
  case case10 => exact keeps_look R hev _
  case case11 => exact spend0 (keeps_pointer hev _) fun r => keeps_pure (by simp)
  case case12 => exact keeps_look R hev _
  case case13 => exact spend0 (hev _) fun v => (keeps_through R _ v).more (by simp)
  case case14 => exact keeps_look R hev _
  case case15 => exact spend0 (hev _) fun v => spend0 keeps_truth fun b => keeps_pure (by simp)
  case case16 => exact spend0 (hev _) fun v => spend0 keeps_truth fun b => keeps_ite (hev _).any (keeps_pure (by simp))
  case case17 => exact spend0 (hev _) fun v => spend0 keeps_truth fun b => keeps_ite (keeps_pure (by simp)) (hev _).any
  case case18 => exact spend0 (hev _) fun v => spend0 (hev _) fun u => lifted (binary_fits R _ v u) (Nat.zero_le _)
  case case19 => exact spend0 (hev _) fun v => lifted (cast_fits R _ v) (Nat.zero_le _)
  case case20 =>
    refine spend0 (hev _) fun v => ?_
    split
    · exact keeps_pure (by simp)
    · exact keeps_early (by simp)
    · exact keeps_fails
  case case21 => exact spend0 (hev _) fun v => keeps_pure (by simp)
  case case22 => exact spend0 (hev _) fun v => keeps_pure (by simp)
  case case23 => exact spend0 (hev _) fun v => spend0 (hev _) fun u => keeps_pure (by enough)
  case case24 =>
    refine spend0 keeps_here fun h => ?_
    dsimp only; apply keeps_ite
    · exact keeps_fails
    · refine spend0 (keeps_inits hev _) fun vs => ?_
      apply keeps_ite
      · exact keeps_pure (by enough)
      · refine spend0 (hev _) fun v => keeps_pure ?_
        have := weighs_others (w := w) vs v
        simp; omega
  case case25 => intro s; simp
  case case26 =>
    refine spend0 (keeps_args hev _) fun vs => keeps_ite ?_ (keeps_pure (by simp))
    split
    · exact keeps_pure (by simp)
    · exact keeps_fails
  case case27 =>
    refine keeps_while (spend0 (hev _) fun v => spend0 keeps_truth fun b => ?_) (hev _)
    apply keeps_ite
    · exact spend0 (hev _) fun _ => keeps_pure (by simp)
    · exact keeps_pure (by simp)
  case case28 => exact keeps_fails
  case case29 =>
    refine spend0 (keeps_args hev _) fun vs => ?_
    split
    · exact keeps_pure (by simp)
    · exact keeps_fails
  case case30 =>
    refine spend0 (keeps_variable _) fun a => spend0 (keeps_args hev _) fun vs => ?_
    split
    · exact spend0 (keeps_lookAt _) fun g => ((keeps_applyTo T R hev g) vs).more (by enough)
    · exact ((keeps_applyTo T R hev _) vs).more (by enough)
    · exact (keeps_callFn T R hev _ vs).more (by enough)
  case case31 => exact keeps_callMethod T R hev _ _ _
  case case32 => exact spend (keeps_push _) (by simp) fun _ => keeps_pure (by simp)
  case case33 =>
    refine spend0 (hev _) fun v => spend (keeps_lift (bind_fits _ v)) (by simp) fun a => ?_
    split
    · exact spend (keeps_push _) (by simp) fun _ => keeps_pure (by simp)
    · exact spend0 (hev _) fun _ => keeps_fails
  case case34 => exact spend0 (hev _) fun v => keeps_pure (by simp)
  case case35 => exact keeps_block (keeps_seq hev _)
  case case36 =>
    refine spend0 (hev _) fun v => spend (keeps_lift (bind_fits _ v)) (by simp) fun a => ?_
    split
    · exact spend (keeps_push _) (by simp) fun _ => keeps_pure (by simp)
    · exact keeps_pure (by simp)
  case case37 => exact keeps_block (spend0 (hev _) fun v => spend0 keeps_truth fun b => keeps_ite (hev _).any (hev _).any)
  case case38 => exact spend0 (hev _) fun v => (keeps_arms hev _ v).more (by simp)
  case case39 => exact spend0 (hev _) fun v => spend0 (keeps_place hev _) fun r => spend (keeps_put r v) (by enough) fun _ => keeps_pure (by simp)
  case case40 =>
    refine spend0 (hev _) fun v => spend0 (keeps_place hev _) fun r => spend0 (keeps_lookAt r) fun u => ?_
    exact spend (keeps_lift (binary_fits R _ u v)) (Nat.zero_le _) fun x => spend (keeps_put r x) (by enough) fun _ => keeps_pure (by simp)
  case case41 => intro s; simp
  case case42 => intro s; simp
  case case43 => exact spend0 (hev _) fun v => keeps_early (by simp)
  case case44 =>
    refine spend0 (hev _) fun v => ?_
    split
    · rename_i l h
      have hl := items_weigh (w := w) h
      rw [weighs_sum] at hl
      refine (keeps_loop (fun v : Val X => v.weigh w) ?_ l).more (by simp; omega)
      intro v; refine spend (k := v.weigh w) ?_ (Nat.le_refl _) fun _ => spend0 (hev _) fun _ => keeps_pure (by simp)
      refine spend (keeps_lift (bind_fits _ v)) (Nat.le_refl _) fun a => ?_
      split
      · exact (keeps_push _).more (by enough)
      · exact keeps_fails
    · exact keeps_fails
  all_goals exact keeps_fails
end

theorem eval_keeps (T : Texts) (R : Reads X) (n : Nat) (e : Rs) : Keeps w 0 (eval T R n e) := by
  induction n generalizing e with
  | zero => exact keeps_fails
  | succ n ih => exact step_keeps T R ih e

/-! ## The posts of a feed -/

/-- The posts of a list of feed items, in order. -/
def postsOf (is : List (FeedItem X)) : List Entry.Post := is.filterMap fun i => match i.item with | .post p => some p | _ => none

/-- 1 for `p`, and 0 for every other post. -/
def one (p : Entry.Post) : Entry.Post → Nat := fun q => if q = p then 1 else 0

theorem weigh_items (R : Reads X) (is : List (FeedItem X)) : weighs w (is.map (itemV R)) = ((postsOf is).map w).sum := by
  induction is with
  | nil => simp [postsOf]
  | cons i is ih =>
    obtain ⟨n, i⟩ := i
    cases i <;> simp [itemV, postsOf] at ih ⊢ <;> exact ih

theorem asItem_weigh {R : Reads X} {v : Val X} {i} (h : asItem R v = some i) : ((postsOf [i]).map w).sum = v.weigh w := by
  unfold asItem at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp at h; subst h; simp [postsOf])

theorem asItems_weigh {R : Reads X} {vs : List (Val X)} {is} (h : asItems R vs = some is) : ((postsOf is).map w).sum = weighs w vs := by
  induction vs generalizing is with
  | nil => simp [asItems] at h; subst h; simp [postsOf]
  | cons v vs ih =>
    simp only [asItems] at h; split at h
    · rename_i i is' h1 h2; simp at h; subst h
      have h1 := asItem_weigh (w := w) h1; have h2 := ih h2
      rw [show postsOf (i :: is') = postsOf [i] ++ postsOf is' from List.filterMap_append (l := [i])]
      simp [h1, h2]
    · simp at h

theorem count_one (p : Entry.Post) (l : List Entry.Post) : (l.map (one p)).sum = l.count p := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons, List.sum_cons, List.count_cons, ih, one, beq_iff_eq]; omega

/-- For any weight: what is selected weighs no more than what came in. -/
theorem runSelector_weighs {T : Texts} {R : Reads X} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r} (h : runSelector T R n q cs = .ok r) :
    ((postsOf r.items).map w).sum ≤ ((postsOf cs).map w).sum := by
  have hk : Keeps w (weighs w (cs.map (itemV R))) (runM T R n q cs) := by
    refine Keeps.bind (k := 0) ?_ (Nat.zero_le _) fun s => ?_
    · exact (keeps_runText (fun e => eval_keeps T R n e) _ _ _ _).more (by simp)
    · exact (keeps_runText (fun e => eval_keeps T R n e) _ _ _ _).more (by simp)
  have h0 := hk []
  unfold runSelector result at h
  split at h
  · rename_i v hv
    split at hv
    · rename_i a t ha; simp at hv; subst hv
      rw [ha] at h0; simp only [weight_val, weighStack_nil] at h0
      split at h
      · rename_i s hs; simp at h; subst h
        rw [weigh_items] at h0
        unfold asSelected at hs
        repeat' split at hs
        all_goals first | (simp at hs; done) | skip
        rename_i fs _ _ a b ha' hb _ _ is ls hi hl
        simp at hs; subst hs
        have := asItems_weigh (w := w) hi
        have := weighFields_find w ha'
        simp at h0 this ⊢; omega
      · simp at h
    all_goals simp at hv
  · simp at h

/-- **The ads blender and the insertions make no post and copy none**, for any texts, any outside world and any fuel: no post is in the
feed more often than it came in. Equal posts are equal in every field, so none was edited. -/
theorem runSelector_count {T : Texts} {R : Reads X} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r} (h : runSelector T R n q cs = .ok r)
    (p : Entry.Post) : (postsOf r.items).count p ≤ (postsOf cs).count p := by
  rw [← count_one, ← count_one]; exact runSelector_weighs h

theorem runSelector_mem {T : Texts} {R : Reads X} {n : Nat} {q : Query X} {cs : List (FeedItem X)} {r} (h : runSelector T R n q cs = .ok r)
    {x : FeedItem X} (hx : x ∈ r.items) {p : Entry.Post} (hp : x.item = .post p) : ∃ y ∈ cs, y.item = .post p := by
  have mem : ∀ {is : List (FeedItem X)}, p ∈ postsOf is ↔ ∃ y ∈ is, y.item = .post p := by
    intro is; simp only [postsOf, List.mem_filterMap]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    split <;> simp_all
  have h1 := runSelector_count h p
  exact mem.1 (List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 (mem.2 ⟨x, hx, hp⟩)) h1))

end BlenderProof
