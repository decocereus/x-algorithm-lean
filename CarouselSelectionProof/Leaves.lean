import CarouselSelectionProof.Steps

/-! What each parsed function below `take_distinct` and `select_videos` computes on a post that has its fields. -/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof (Late prefixName prefixFn prefix_run)
variable {F : Type}

/-! ## Fields -/

section
variable (c : Clip F)
theorem clip_author : assoc "author_id" c.post.fields = some (u64 c.more.author) := c.has.author
theorem clip_via : assoc "retweeted_user_id" c.post.fields = some (optV u64 c.more.via) := c.has.via
theorem clip_reply : assoc "in_reply_to_tweet_id" c.post.fields = some (optV u64 c.more.replyTo) := c.has.replyTo
theorem clip_quoted : assoc "quoted_tweet_id" c.post.fields = some (optV u64 c.more.quoted) := c.has.quoted
theorem clip_video : assoc "has_video" c.post.fields = some (optV boolV c.more.hasVideo) := c.has.hasVideo
theorem clip_count : assoc "media_count" c.post.fields = some (optV i32V c.more.mediaCount) := c.has.mediaCount
theorem clip_aspect : fieldV "video_aspect_ratio" c.enc = some (optV .flt c.more.aspect) := c.has.aspect
theorem clip_codes : fieldV "semantic_ids" c.enc = some (optV codesV c.more.codes) := c.has.codes
theorem clip_vector : fieldV "video_embedding" c.enc = some (optV vectorV c.more.vector) := c.has.vector
theorem clip_quotes : fieldV "quoted_tweet_id" c.enc = some (optV u64 c.more.quoted) := c.has.quoted
theorem clip_media : fieldV "video_media_id" c.enc = some (optV u64 c.post.facts.media) := c.post.has.media
theorem clip_rd (fm : FloatModel F) (s : Env F) : rd fm s c.enc = some c.enc := rfl
end

/-! ## Three functions that read one field or two -/

section
variable (fm : FloatModel F) (c : Clip F) (s : Env F)

theorem author_run : authorFn fm [.val c.enc] s = .ok (u64 c.author) s := by
  cases h : c.more.via <;> simp [authorFn, Src.originalAuthor, rust, Clip.enc, clip_author, clip_via, h, Clip.author]

theorem open_run : TopKProof.openFn fm [.val c.enc] s = .ok (.flt (c.opened fm)) s := by
  obtain ⟨rest, e1, e2⟩ := c.has.opening
  cases h : c.more.opening <;> simp [TopKProof.openFn, TopKProof.Src.videoOpenScore, rust, Clip.enc, e1, e2, h, Clip.opened]

theorem video_run : TopKProof.isVideoFn fm [.val c.enc] s = .ok (.bool c.eligible) s := by
  obtain ⟨rest, e1, e2⟩ := c.has.opening
  cases h1 : c.more.hasVideo with
  | none => simp [TopKProof.isVideoFn, TopKProof.Src.isCarouselVideo, rust, Clip.enc, clip_video, h1, Clip.eligible]
  | some b => cases b <;> cases h2 : c.more.mediaCount <;> cases h3 : c.more.replyTo <;>
      simp [TopKProof.isVideoFn, TopKProof.Src.isCarouselVideo, rust, Clip.enc, clip_video, clip_count, clip_reply, e1, e2, h1, h2, h3, Clip.eligible]

theorem vertical_run : verticalFn fm [.val c.enc] s = .ok (.bool (c.vertical fm)) s := by
  have body : eval { verticalCtx fm with clos := [], self := "Self" }
      (.blk (.cons (.mcall (.field (.var "candidate") "video_aspect_ratio") "is_some_and" .nil
        (.cons (.clos (.cons (.var "ratio") .nil) (.bin "<" (.var "ratio") (.path "MAX_VERTICAL_ASPECT_RATIO"))) .nil)) .nil))
      [("candidate", c.enc)] = .ok (.bool (c.vertical fm)) [("candidate", c.enc)] := by
    refine blk_last (by intro _ _ _ _ h; cases h) ?_
    exact someAnd_run .flt c.more.aspect (fun r => fm.lt r (fm.lit 10 1)) (fun r => [("ratio", .flt r)]) (by kernel_rfl)
      (field_run (var_run (l := 0) (v := c.enc) (by kernel_rfl)) (clip_rd c _ _) (clip_aspect c)) (fun _ => by kernel_rfl)
      (fun r _ => Eq.trans (bin_run (x := .flt r) (y := .flt (fm.lit 10 1)) (var_run (l := 1) (by kernel_rfl)) (path_run (by decide) (by kernel_rfl)) rfl rfl) (by kernel_rfl))
  refine Eq.trans (callFn_run (G := verticalCtx fm) (self := "Self") (as := [.val c.enc]) (e := [("candidate", c.enc)]) (by kernel_rfl) (by kernel_rfl) (.inl body)
    (by kernel_rfl)) ?_
  kernel_rfl
end

/-! ## `CarouselScoring::rank` -/

theorem rank_run {P : Parts F} {sv : Val F} {score : Late F → F} (h : Scores P sv score) (a b : Clip F) (s : Env F) :
    P.rank [.val sv, .val a.enc, .val b.enc] s = .ok (ordV (order P.fm score a b)) s := by
  have h1 := fun s => rd_of (fm := P.fm) (s := s) h.value
  have h2 := h.score
  have h3 := TopKProof.coerce_self sv
  have o := open_run P.fm
  simp only [Clip.enc] at h2 o
  cases e : P.fm.total (score b.post) (score a.post) <;>
    simp [Parts.rank, TopKProof.Src.rank, rust, Clip.enc, h1, h2, h3, o, thenWithMeth, order, e, TopKProof.coerce_ordering]

/-! ## `semantic_id_prefix` -/

theorem code_run (fm : FloatModel F) (n : Nat) (c : Clip F) (s : Env F) : codeFn fm [.val c.enc, .val (usz n)] s = .ok (optV codesV (c.code n)) s := by
  have body : eval { codeCtx fm with clos := [], self := "PostCandidate" }
      (.blk (.cons (.mcall (.mcall (.mcall (.field (.var "self") "semantic_ids") "as_deref" .nil .nil) "filter" .nil (.cons (.clos (.cons (.var "codes") .nil)
        (.and (.bin ">=" (.mcall (.var "codes") "len" .nil .nil) (.var "levels")) (.bin ">" (.var "levels") (.int 0 "")))) .nil)) "map" .nil
        (.cons (.clos (.cons (.var "codes") .nil) (.addr (.call (.var "&[..]") (.cons (.var "codes") (.cons (.var "levels") .nil))))) .nil)) .nil))
      [("levels", usz n), ("self", c.enc)] = .ok (optV codesV (c.code n)) [("levels", usz n), ("self", c.enc)] := by
    refine blk_last (by intro _ _ _ _ h; cases h) ?_
    refine optMap_run codesV codesV (c.more.codes.filter fun l => decide (n ≤ l.length) && decide (0 < n)) (·.take n) (fun l => [("codes", codesV l)]) (by kernel_rfl)
      (optFilter_run codesV c.more.codes (fun l => decide (n ≤ l.length) && decide (0 < n)) (fun l => [("codes", codesV l)]) (by kernel_rfl) ?_ (fun _ => by kernel_rfl) ?_)
      (fun _ => by kernel_rfl) ?_
    · exact Eq.trans (meth_run (f := sameMeth) (by kernel_rfl) (field_run (var_run (l := 0) (v := c.enc) (by kernel_rfl)) (clip_rd c _ _) (clip_codes c)) (args_nil _)
        (rd_optV _ _ _ _)) rfl
    · intro l _
      refine and_run ?_ fun _ => ?_
      · refine Eq.trans (bin_run (len_run (vs := l.map i32V) (by kernel_rfl) (var_run (l := 2) (by kernel_rfl))) (var_run (l := 1) (v := usz n) (by kernel_rfl)) (rd_usz _ _ _) (rd_usz _ _ _)) ?_
        rw [List.length_map]
        exact ge_run _ _ _ _
      · exact Eq.trans (bin_run (y := .int .lit 0) (var_run (l := 1) (v := usz n) (by kernel_rfl)) (by kernel_rfl) (rd_usz _ _ _) rfl) (pos_run _ _ _)
    · intro l hl
      have fits : n ≤ l.length := by
        have := (Option.filter_eq_some_iff.mp hl).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      rw [addr_run]
      refine Eq.trans (call_run (f := prefixFn) (by kernel_rfl) (by kernel_rfl)
        (args_var (l := 2) (v := codesV l) (by kernel_rfl) (args_var (l := 1) (v := usz n) (by kernel_rfl) (args_nil _)))) ?_
      refine Eq.trans (prefix_run (l.map i32V) n _ (by rw [List.length_map]; exact fits)) ?_
      rw [← List.map_take]
      rfl
  refine Eq.trans (callFn_run (G := codeCtx fm) (self := "PostCandidate") (as := [.val c.enc, .val (usz n)]) (e := [("self", c.enc), ("levels", usz n)]) (by kernel_rfl)
    (by kernel_rfl) (.inl body) (by kernel_rfl)) ?_
  cases c.code n <;> kernel_rfl

/-! ## `cosine_similarity` -/

/-- Two `f32` numbers, and three `f64` numbers. -/
def pair32 (p : F × F) : Val F := .tup [num32 p.1, num32 p.2]
def triple (t : F × F × F) : Val F := .tup [.flt t.1, .flt t.2.1, .flt t.2.2]
theorem zip_pairs (a b : List F) : List.zipWith (fun x y => (.tup [x, y] : Val F)) (a.map num32) (b.map num32) = (a.zip b).map pair32 := by
  induction a generalizing b with
  | nil => rfl
  | cons x a ih => cases b with
    | nil => rfl
    | cons y b => exact congrArg (pair32 (x, y) :: ·) (ih b)

def sumTree : Rs := .mcall (.mcall (.mcall (.var "a") "iter" .nil .nil) "zip" .nil (.cons (.var "b") .nil)) "fold" .nil
  (.cons (.tup (.cons (.flt 0 1) (.cons (.flt 0 1) (.cons (.flt 0 1) .nil)))) (.cons (.clos
    (.cons (.tup (.cons (.var "d") (.cons (.var "na") (.cons (.var "nb") .nil)))) (.cons (.tup (.cons (.var "x") (.cons (.var "y") .nil))) .nil))
    (.blk (.cons (.letS (.tup (.cons (.var "x") (.cons (.var "y") .nil))) .nil
        (.tup (.cons (.call (.var "f64::from") (.cons (.var "x") .nil)) (.cons (.call (.var "f64::from") (.cons (.var "y") .nil)) .nil))) .nil)
      (.cons (.tup (.cons (.bin "+" (.var "d") (.bin "*" (.var "x") (.var "y"))) (.cons (.bin "+" (.var "na") (.bin "*" (.var "x") (.var "x")))
        (.cons (.bin "+" (.var "nb") (.bin "*" (.var "y") (.var "y"))) .nil)))) .nil)))) .nil))
def normTree : Rs := .or (.bin "==" (.var "norm_a") (.flt 0 1)) (.bin "==" (.var "norm_b") (.flt 0 1))
def quotTree : Rs := .bin "/" (.var "dot") (.bin "*" (.mcall (.var "norm_a") "sqrt" .nil .nil) (.mcall (.var "norm_b") "sqrt" .nil .nil))
def cosineTree : Rs := .blk (.cons (.letS (.tup (.cons (.var "dot") (.cons (.var "norm_a") (.cons (.var "norm_b") .nil)))) .nil sumTree .nil)
  (.cons (.ite normTree (.blk (.cons (.semi (.ret (.flt 0 1))) .nil)) (.tup .nil)) (.cons quotTree .nil)))
def sliceParam (n : String) : Rs := .param (.var n) (.addr (.arr (.cons (.ty "f32" .nil) .nil)))
theorem cosine_shape : Src.cosineSimilarity = .fn "cosine_similarity" (.cons (sliceParam "a") (.cons (sliceParam "b") .nil)) (.ty "f64" .nil) cosineTree := by kernel_rfl

section
variable (fm : FloatModel F) (root : F → F) (a b : List F)
def inCosine : Ctx F := { cosineCtx fm root with clos := [], self := "Self" }
def cosineVars : Env F := [("b", vectorV b), ("a", vectorV a)]

theorem sum_run : eval (inCosine fm root) sumTree (cosineVars a b) =
    .ok (triple ((a.zip b).foldl (sums fm) (fm.lit 0 1, fm.lit 0 1, fm.lit 0 1))) (cosineVars a b) := by
  have zipped : eval (inCosine fm root) (.mcall (.mcall (.var "a") "iter" .nil .nil) "zip" .nil (.cons (.var "b") .nil)) (cosineVars a b) =
      .ok (.list ((a.zip b).map pair32)) (cosineVars a b) := by
    refine Eq.trans (lib_run M.zip (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)
      (iter_run (vs := a.map num32) (by kernel_rfl) (var_run (l := 0) (by kernel_rfl))) (args_var (l := 1) (v := vectorV b) (by kernel_rfl) (args_nil _)) (rd_list _ _ _)
      (by kernel_rfl)) ?_
    exact congrArg (fun l => Res.ok (Val.list l) (cosineVars a b)) (zip_pairs a b)
  exact fold_run pair32 triple (sums fm) (a.zip b) (fm.lit 0 1, fm.lit 0 1, fm.lit 0 1)
    (fun t p => [("y", num32 p.2), ("x", num32 p.1), ("nb", .flt t.2.2), ("na", .flt t.2.1), ("d", .flt t.1)])
    (by kernel_rfl) (by intro _ h; cases h) (by intro _ _ h; cases h) zipped (by kernel_rfl) (fun _ _ => by kernel_rfl) (fun _ _ => by kernel_rfl)

/-- The body ends by `return` if a norm is 0, and else at its end. -/
theorem cosine_body : eval (inCosine fm root) cosineTree (cosineVars a b) = .ok (.flt (cosine fm root a b)) (cosineVars a b) ∨
    eval (inCosine fm root) cosineTree (cosineVars a b) = .ret (.flt (cosine fm root a b)) (cosineVars a b) := by
  have sum := sum_run fm root a b
  unfold cosine
  generalize (a.zip b).foldl (sums fm) (fm.lit 0 1, fm.lit 0 1, fm.lit 0 1) = t at sum ⊢
  obtain ⟨d, x, y⟩ := t
  let s : Env F := ("norm_b", .flt y) :: ("norm_a", .flt x) :: ("dot", .flt d) :: cosineVars a b
  have first : eval (inCosine fm root) cosineTree (cosineVars a b) = Res.pop (cosineVars a b).length (stmts (inCosine fm root)
      (.cons (.ite normTree (.blk (.cons (.semi (.ret (.flt 0 1))) .nil)) (.tup .nil)) (.cons quotTree .nil)) s) := by
    unfold cosineTree
    rw [blk_run]
    exact congrArg (Res.pop (cosineVars a b).length) (let_run [("norm_b", .flt y), ("norm_a", .flt x), ("dot", .flt d)] sum (by kernel_rfl))
  have norms : eval (inCosine fm root) normTree s = .ok (.bool (fm.eq x (fm.lit 0 1) || fm.eq y (fm.lit 0 1))) s := or_run (by kernel_rfl) fun _ => by kernel_rfl
  have zero : eval (inCosine fm root) (.flt 0 1) s = .ok (.flt (fm.lit 0 1)) s := by kernel_rfl
  have last : stmts (inCosine fm root) (.cons quotTree .nil) s = .ok (.flt (fm.div d (fm.mul (root x) (root y)))) s := by kernel_rfl
  rw [first]
  dsimp only
  cases h : fm.eq x (fm.lit 0 1) || fm.eq y (fm.lit 0 1) with
  | true =>
    rw [h] at norms
    refine .inr ?_
    rw [guard_ret norms zero]
    exact congrArg (Res.ret (.flt (fm.lit 0 1))) (pop_three _ _ _ (cosineVars a b))
  | false =>
    rw [h] at norms
    refine .inl ?_
    rw [guard_skip norms (popTo_self s), last]
    exact congrArg (Res.ok (Val.flt (fm.div d (fm.mul (root x) (root y))))) (pop_three _ _ _ (cosineVars a b))

/-- **The parsed `cosine_similarity`**, on two slices of any lengths. -/
theorem cosine_run (s : Env F) : cosineFn fm root [.val (vectorV a), .val (vectorV b)] s = .ok (.flt (cosine fm root a b)) s := by
  unfold cosineFn
  rw [cosine_shape]
  refine Eq.trans (callFn_run (G := cosineCtx fm root) (self := "Self") (e := [("a", vectorV a), ("b", vectorV b)]) (s' := cosineVars a b) (v := .flt (cosine fm root a b)) (by kernel_rfl)
    (by kernel_rfl) (cosine_body fm root a b) (by kernel_rfl)) ?_
  kernel_rfl
end

end CarouselSelectionProof
