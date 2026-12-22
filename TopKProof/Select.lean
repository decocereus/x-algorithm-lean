import TopKProof.Leaves

/-! `select` run against its context, for whatever `sort` returns. -/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type}

/-- A `SelectResult`. -/
def picked (r : List (Post F) × List (Post F)) : Val F :=
  .struct "SelectResult" [("selected", .list (r.1.map Post.enc)), ("non_selected", .list (r.2.map Post.enc))]

/-- The parsed `select`, given that the parsed `sort` returned the contenders in the order `order`. -/
theorem select_of_sort {W : World F} {q : Request F} {score : Post F → F} (h : Scores W q score)
    (T : TotalLaws W.sel.fm) (hS : StableSort W.sel.stable) (cs order : List (Post F)) (s : Env F)
    (hs : ∀ s, W.sel.sort [.val me, .val (.list ((contenders q cs).map Post.enc))] s =
      .ok (.list (order.map Post.enc)) s) :
    W.select [.val me, .val q.enc, .val (.list (cs.map Post.enc))] s =
      .ok (picked (pickFrom W.sel.fm score q order cs)) s := by
  simp only [me, contenders] at hs
  simp [World.select, Src.select, rust, me, limitConst_eq, limit, allowedName, -List.map_map, -List.map_take]
  rw [splitF_eq _ Post.enc (carouselOnly q)]
  · simp [rust, hs, Nat.min_le_right, -List.map_map, -List.map_take]
    rw [mapF_eq _ Post.enc Post.clear Post.enc]
    · have h1 : (order.map Post.enc).take (min 50 order.length) = (order.take limit).map Post.enc := by
        rw [← List.map_take, limit, ← List.take_take, List.take_length]
      have h2 : (order.map Post.enc).drop (min 50 order.length) ++
          ((cs.filter (carouselOnly q)).map Post.clear).map Post.enc = (leftOver q order cs).map Post.enc := by
        rw [← List.map_drop, ← List.map_append, leftOver, limit]
        congr 2
        by_cases h : 50 ≤ order.length
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]
      cases hq : q.carousel with
      | false =>
        simp [rust, hq, h1, h2, picked, pickFrom, extras, -List.map_map, -List.map_take]
      | true =>
        simp [rust, hq, h1, h2, -List.map_map, -List.map_take]
        rw [splitF_eq _ Post.enc (allowed q)]
        · simp [rust, top_eq h T hS, fromQueryFn, -List.map_map, -List.map_take]
          have e : (leftOver q order cs).filter (fun a => carouselVideo a && !seen q a && allowed q a) =
              (leftOver q order cs).filter (eligible q) :=
            List.filter_congr fun c _ => by simp [eligible, Bool.and_comm]
          rw [e, ← List.map_append]
          simp only [picked, pickFrom, extras, hq, ite_true, ranking]
        · intro c _
          simp [rust]
          rw [allowedCall_eq _ q c _ _ rfl]
          simp [rust]
    · intro c _
      have e := clear_enc c
      simp only [Post.enc] at e ⊢
      simp only [Val.struct.injEq, true_and] at e
      simp [rust]
      exact e
  · intro c _
    simp [rust, carouselOnly]

/-- If `sort` panics, so does `select`. -/
theorem select_of_panic {W : World F} {q : Request F} (cs : List (Post F)) (s : Env F)
    (hs : ∀ s, W.sel.sort [.val me, .val (.list ((contenders q cs).map Post.enc))] s = .panic) :
    W.select [.val me, .val q.enc, .val (.list (cs.map Post.enc))] s = .panic := by
  simp only [me, contenders] at hs
  simp [World.select, Src.select, rust, me, limitConst_eq, limit, allowedName, -List.map_map, -List.map_take]
  rw [splitF_eq _ Post.enc (carouselOnly q)]
  · simp [rust, hs, -List.map_map, -List.map_take]
  · intro c _
    simp [rust, carouselOnly]

/-- `sort` sees nothing of the caller's variables. -/
theorem sort_env (L : SelectorProof.Link F) (vs : List (Val F)) (s : Env F) (r : Option (Val F))
    (h : L.sort [.val me, .val (.list vs)] s = orPanic r s) (s' : Env F) :
    L.sort [.val me, .val (.list vs)] s' = orPanic r s' := by
  simp only [Link.sort, SelectorProof.Src.sort, callFn] at h ⊢
  generalize Rs.blk _ = body at h ⊢
  simp [frame, argsOk, paramName, refOk, isRef, rd, me, copyOut, need] at h ⊢
  generalize eval _ body _ = r' at h ⊢
  cases r' <;> cases r <;> simp_all [orPanic]

end TopKProof
