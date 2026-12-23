import BlenderProof.Keeps

/-! The library functions keep posts: what each gives weighs no more than what it was given. -/
namespace BlenderProof
open Bridge (Rs)
open ForYou

variable {X : Type} {w : Entry.Post → Nat}

macro "leaf" : tactic => `(tactic| first
  | exact Fits.error
  | (refine Fits.ok ?_; simp; done)
  | (refine Fits.ok ?_; simp; omega))

theorem weighs_nats (l : List Nat) : weighs w (l.map (nat : Nat → Val X)) = 0 := weighs_zero w (by simp)
@[simp] theorem weigh_nats (l : List Nat) : (nats l : Val X).weigh w = 0 := by simp [nats, weighs_nats]
@[simp] theorem weighs_upTo (a b : Int) : weighs w (upTo a b : List (Val X)) = 0 := weighs_nats _

theorem items_weigh {v : Val X} {l : List (Val X)} (h : items v = some l) : weighs w l ≤ v.weigh w := by
  unfold items at h; split at h <;> simp at h <;> subst h <;> simp

theorem flat_weigh {l r : List (Val X)} (h : flat l = some r) : weighs w r ≤ weighs w l := by
  induction l generalizing r with
  | nil => simp [flat] at h; subst h; simp
  | cons v l ih =>
    simp only [flat] at h; split at h
    · rename_i h1 h2; simp at h; subst h
      have := items_weigh (w := w) h1; have := ih h2; simp; omega
    · simp at h

theorem unzipped_weigh {l : List (Val X)} {p} (h : unzipped l = some p) : weighs w p.1 + weighs w p.2 ≤ weighs w l := by
  induction l generalizing p with
  | nil => simp [unzipped] at h; subst h; simp
  | cons v l ih =>
    unfold unzipped at h; split at h
    · simp_all
    · rename_i he; cases he
      cases hu : unzipped l with
      | none => simp [hu] at h
      | some q => simp [hu] at h; subst h; have := ih hu; simp; omega
    · simp at h

theorem compared_fits {op r} : Fits w 0 (compared op r : Res (Val X)) := by unfold compared; repeat' apply fits_ite
                                                                            all_goals leaf
theorem small_fits {n s} : Fits w 0 (small n s : Res (Val X)) := by unfold small; repeat' apply fits_ite
                                                                    all_goals leaf
theorem binary_fits (R : Reads X) (op a b) : Fits w 0 (binary R op a b) := by
  unfold binary; split <;> (try dsimp only) <;> repeat' apply fits_ite
  all_goals first | leaf | exact compared_fits | exact small_fits
theorem cast_fits (R : Reads X) (t v) : Fits w 0 (castTo R t v) := by
  unfold castTo; dsimp only; repeat' apply fits_ite
  all_goals (try split) <;> leaf
theorem postField_fits (f p) : Fits w 0 (postField f p : Res (Val X)) := by
  unfold postField; split
  all_goals first
    | leaf
    | (refine Fits.ok ?_; simp only [weight_val, weigh_opt]; cases Entry.Post.sfaScore p <;> simp; done)
    | (refine Fits.ok ?_; simp only [weight_val, weigh_opt]; cases Entry.Post.predictedDwellSec p <;> simp; done)
theorem field_fits (R : Reads X) (f v) : Fits w (v.weigh w) (field R f v) := by
  unfold field; split
  · split
    · rename_i h; exact Fits.ok (by simpa using weighFields_find w h)
    · leaf
  · split
    · rename_i h
      refine Fits.ok ?_
      cases hn : place? f with
      | none => simp [hn] at h
      | some n => simp [hn] at h; simpa using weighs_get w h
    · leaf
  · exact (postField_fits _ _).more (Nat.zero_le _)
  · exact (postField_fits _ _).more (Nat.zero_le _)
  all_goals leaf
theorem index_fits (v i : Val X) : Fits w (v.weigh w) (index v i) := by
  unfold index; split
  · split
    · rename_i h; exact Fits.ok (by simpa using weighs_get w h)
    · leaf
  · split
    · exact Fits.ok (by simpa using weighs_drop w _ _)
    · leaf
  · split
    · exact Fits.ok (by simpa using Nat.le_trans (weighs_drop w _ _) (weighs_take w _ _))
    · leaf
  · leaf

theorem weighs_windows (n : Nat) (l : List (Val X)) : weighs w (windows n l) = 0 := by
  induction l with
  | nil => simp [windows]
  | cons v l ih =>
    simp only [windows]; split
    · simp only [weighs_cons, Val.weigh, weighs_map_borrow, ih]
    · simp
theorem weighs_chunks (k : Nat) (l : List (Val X)) (h : l.length ≤ k) : weighs w (chunks 2 k l) + weighs w (l.drop (l.length / 2 * 2)) = weighs w l := by
  induction k generalizing l with
  | zero => have : l = [] := by simpa using h
            subst this; simp [chunks]
  | succ k ih =>
    simp only [chunks]; split
    · rename_i h2
      have h3 := ih (l.drop 2) (by simp; omega)
      have h4 := weighs_split w 2 l
      rw [List.drop_drop, List.length_drop, show 2 + (l.length - 2) / 2 * 2 = l.length / 2 * 2 by omega] at h3
      simp only [weighs_cons, Val.weigh]; omega
    · rename_i h2; rw [show l.length / 2 * 2 = 0 by omega]; simp
theorem weighs_zipIdx (l : List (Val X)) (k : Nat) : weighs w ((l.zipIdx k).map fun p => .tup [nat p.2, p.1]) = weighs w l := by
  induction l generalizing k with
  | nil => simp
  | cons v l ih => simp [ih]
theorem weighs_zip (l r : List (Val X)) : weighs w ((l.zip r).map fun p => .tup [p.1, p.2]) ≤ weighs w l + weighs w r := by
  induction l generalizing r with
  | nil => simp
  | cons v l ih => cases r with
    | nil => simp
    | cons u r => have := ih r; simp; omega

theorem sum'_fits (R : Reads X) (a l) : Fits w (a.weigh w) (sumOf.sumOf' R a l) := by
  induction l generalizing a with
  | nil => simp only [sumOf.sumOf']; leaf
  | cons v l ih =>
    simp only [sumOf.sumOf']; split
    · rename_i h; exact (ih _).more (Nat.le_trans (binary_fits R _ _ _ _ h) (Nat.zero_le _))
    · leaf
theorem sum_fits (R : Reads X) (l) : Fits w (weighs w l) (sumOf R l) := by
  unfold sumOf; split
  · leaf
  · leaf
  · split
    · rename_i h; exact (sum'_fits R _ _).more (Nat.le_trans (binary_fits R _ _ _ _ h) (Nat.zero_le _))
    · leaf
theorem least_fits (o) (l : List (Val X)) (b) : Fits w (weighs w l + weighs w b.toList) (least o l b) := by
  induction l generalizing b with
  | nil => simp only [least]; leaf
  | cons v l ih =>
    cases b with
    | none => simp only [least]; exact (ih _).more (by simp; omega)
    | some b =>
      simp only [least]; split
      · refine (ih _).more ?_; split <;> simp <;> omega
      · leaf
theorem copy_fits (v : Val X) : Fits w 0 v.copy := by
  unfold Val.copy; split
  · leaf
  · rename_i h; exact Fits.ok (by simp [weigh_free w v (by simpa using h)])

theorem listMethod_fits (R : Reads X) (m l as) : Fits w (weighs w l + weighs w as) (listMethod R m l as) := by
  unfold listMethod; split
  all_goals repeat' apply fits_ite
  all_goals first
    | leaf
    | exact (copy_fits _).more (Nat.zero_le _)
    | exact (sum_fits R l).more (by simp)
    | exact (least_fits _ l .none).more (by simp)
    | (refine Fits.ok ?_; simp only [weight_val, Val.weigh, weighs_zipIdx, weighs_windows]; omega)
    | (refine Fits.ok ?_; have := weighs_head w l; simp only [weight_val, weigh_opt]; omega)
    | (refine Fits.ok ?_; have := weighs_last w l; simp only [weight_val, weigh_opt]; omega)
    | (refine Fits.ok ?_; have := weighs_take w (Int.toNat ‹Int›) l; simp only [weight_val, Val.weigh]; omega)
    | (refine Fits.ok ?_; have := weighs_split w (Int.toNat ‹Int›) l; simp; omega)
    | (split
       · rename_i h; have := flat_weigh (w := w) h; exact Fits.ok (by simp; omega)
       · leaf)
    | (split
       · rename_i h; have := unzipped_weigh (w := w) h; exact Fits.ok (by simp; omega)
       · leaf)
    | (split
       · rename_i r h; have := items_weigh (w := w) h; exact Fits.ok (by simp; omega)
       · leaf)
    | (split
       · rename_i r h; have := items_weigh (w := w) h; have := weighs_zip (w := w) l r; exact Fits.ok (by simp only [weight_val, Val.weigh, weighs_cons, weighs_nil]; omega)
       · leaf)
    | (refine Fits.ok ?_; have := weighs_chunks (w := w) l.length l (Nat.le_refl _); simp only [weight_val, Val.weigh, weighs_cons, weighs_nil]; omega)
    | (refine Fits.ok ?_; rename_i n _; cases h : l[n.toNat]? with
       | none => simp
       | some v => have := weighs_get w h; simp; omega)

theorem optMethod_fits (m) (v : Option (Val X)) (as) : Fits w (weighs w v.toList + weighs w as) (optMethod m v as) := by
  unfold optMethod; split
  all_goals repeat' apply fits_ite
  all_goals first
    | leaf
    | exact (copy_fits _).more (Nat.zero_le _)
    | (split <;> leaf)
theorem intMethod_fits (m a s) (as : List (Val X)) : Fits w 0 (intMethod m a s as) := by
  unfold intMethod; split
  all_goals repeat' apply fits_ite
  all_goals first
    | leaf
    | (refine Fits.ok ?_; split <;> simp)
theorem floatMethod_fits (R : Reads X) (m a d as) : Fits w 0 (floatMethod R m a d as) := by
  unfold floatMethod; split
  all_goals repeat' apply fits_ite
  all_goals first
    | leaf
    | (refine Fits.ok ?_; unfold orderV; split <;> simp; done)
    | (split <;> leaf)

/-- **A method that writes nothing** gives no more than it was given. -/
theorem method_fits (R : Reads X) (m v as) : Fits w (v.weigh w + weighs w as) (method R m v as) := by
  unfold method; split
  · exact (listMethod_fits R m _ as).more (by simp)
  · exact (listMethod_fits R m _ as).more (by simp)
  · exact (optMethod_fits m _ as).more (by simp)
  · exact (optMethod_fits m _ as).more (by simp)
  · exact (intMethod_fits m _ _ as).more (Nat.zero_le _)
  · exact (floatMethod_fits R m _ _ as).more (Nat.zero_le _)
  · split
    · apply fits_ite
      · refine Fits.ok ?_; split <;> simp
      · leaf
    · leaf
  all_goals repeat' apply fits_ite
  all_goals leaf

/-- **A method that writes**: its answer and what it leaves weigh no more than what was there and what it was given. -/
theorem write_fits (m) (v : Val X) (as) : Fits w (v.weigh w + weighs w as) (write m v as) := by
  unfold write; split
  · rename_i l
    have h1 := weighs_head w l; have h2 := weighs_last w l
    have h3 := weighs_perm w (sorted_perm leInt l)
    repeat' apply fits_ite
    all_goals first
      | leaf
      | (refine Fits.ok ?_; simp only [weight_pair, weight_val, weigh_opt, Val.weigh, weighs_nil]; omega)
  · rename_i l n _
    have h1 := weighs_split w n.toNat l
    repeat' apply fits_ite
    all_goals first
      | leaf
      | (refine Fits.ok ?_; simp only [weight_pair, weight_val, Val.weigh, weighs_nil, weighs_cons]; omega)
      | (split
         · rename_i h; have := weighs_erase w h; exact Fits.ok (by simp; omega)
         · leaf)
  · rename_i l a _ x
    have h1 := weighs_insert w l a.toNat x
    repeat' apply fits_ite
    · refine Fits.ok ?_; simp only [weight_pair, weight_val, Val.weigh, weighs_nil, weighs_cons]; omega
    · leaf
    · split
      · split
        · rename_i ha hb; exact Fits.ok (by simp [weighs_swap w ha hb])
        · leaf
      · leaf
    · leaf
  · rename_i l x _
    repeat' apply fits_ite
    · leaf
    · split
      · rename_i h; have := items_weigh (w := w) h; exact Fits.ok (by simp; omega)
      · leaf
    · split
      · rename_i h; have := items_weigh (w := w) h; split
        · leaf
        · exact Fits.ok (by simp; omega)
      · leaf
    · split
      · repeat' apply fits_ite
        all_goals first | leaf | exact Fits.ok (by simp [weighs_split])
      · leaf
    · leaf
  all_goals repeat' apply fits_ite
  all_goals leaf

theorem function_fits (R : Reads X) (f as) : Fits w 0 (libraryFunction R f as) := by
  unfold libraryFunction; repeat' apply fits_ite
  all_goals first | leaf | (split <;> leaf)

/-! ## Patterns -/

mutual
/-- What a pattern binds is part of the value. -/
theorem bind_fits (p : Rs) (v : Val X) : Fits w (v.weigh w) (bindPat p v) := by
  cases p with
  | alt p q =>
    simp only [bindPat]; split
    · exact bind_fits q v
    · exact bind_fits p v
  | tup ps => cases v <;> simp only [bindPat] <;> first | leaf | exact (binds_fits ps _).more (by simp)
  | arr ps => cases v <;> simp only [bindPat] <;> first | leaf | exact (binds_fits ps _).more (by simp)
  | call f ps =>
    cases f with
    | path p =>
      cases v <;> simp only [bindPat] <;> repeat' apply fits_ite
      all_goals first | leaf | exact (binds_fits ps _).more (by simp)
    | _ => simp only [bindPat]; leaf
  | struct n ps b =>
    cases v <;> simp only [bindPat] <;> repeat' apply fits_ite
    all_goals first | leaf | exact (bindFields_fits ps _).more (by simp)
  | path p => simp only [bindPat]; split <;> repeat' apply fits_ite
              all_goals first | leaf | (refine Fits.ok ?_; split <;> simp; done)
  | var x => simp only [bindPat]; leaf
  | bindMut x => simp only [bindPat]; leaf
  | wild => simp only [bindPat]; leaf
  | bool b => cases v <;> simp only [bindPat] <;> first | leaf | (refine Fits.ok ?_; split <;> simp; done)
  | str b => cases v <;> simp only [bindPat] <;> first | leaf | (refine Fits.ok ?_; split <;> simp; done)
  | int b _ => cases v <;> simp only [bindPat] <;> first | leaf | (refine Fits.ok ?_; split <;> simp; done)
  | _ => simp only [bindPat]; leaf
theorem binds_fits (ps : Rs) (vs : List (Val X)) : Fits w (weighs w vs) (bindPats ps vs) := by
  cases ps with
  | nil => cases vs <;> simp only [bindPats] <;> leaf
  | cons p ps =>
    simp only [bindPats]; repeat' apply fits_ite
    · exact (binds_fits ps _).more (weighs_drop w _ _)
    · leaf
    · cases vs with
      | nil => leaf
      | cons v vs =>
        have h1 := bind_fits p v; have h2 := binds_fits ps vs
        dsimp only; split
        · rename_i a b ha hb; have := h1 _ ha; have := h2 _ hb
          exact Fits.ok (by simp at *; omega)
        all_goals leaf
  | _ => simp only [bindPats]; leaf
theorem bindFields_fits (ps : Rs) (fs : List (String × Val X)) : Fits w (weighFields w fs) (bindFields ps fs) := by
  cases ps with
  | nil => simp only [bindFields]; leaf
  | cons p ps =>
    cases p with
    | init f p =>
      cases fs with
      | nil => simp only [bindFields]; leaf
      | cons q fs =>
        obtain ⟨g, v⟩ := q
        have h1 := bind_fits p v; have h2 := bindFields_fits ps fs
        simp only [bindFields]; apply fits_ite
        · split
          · rename_i a b ha hb; have := h1 _ ha; have := h2 _ hb
            exact Fits.ok (by simp at *; omega)
          all_goals leaf
        · leaf
    | _ => simp only [bindFields]; leaf
  | _ => simp only [bindFields]; leaf
end

theorem params_fits (ps : Rs) (vs : List (Val X)) : weight w (params ps vs) ≤ weighs w vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp [params]
  | cons p ps ih' ih =>
    clear ih'; unfold params; split
    · simp
    · rename_i he; cases he; rename_i v vs
      have := ih vs; cases h : params ps vs <;> simp [h] at this ⊢; omega
    · rename_i he; cases he; rename_i v vs
      have := ih vs; cases h : params ps vs <;> simp [h] at this ⊢; omega
    · rename_i he; cases he; rename_i v vs _ _
      have h2 := ih vs
      split
      · rename_i a b ha hb; have := bind_fits (w := w) _ _ _ ha; rw [hb] at h2; simp at *; omega
      · simp
    · simp
  | _ => simp [params]

end BlenderProof
