import CarouselSelectionProof.Take

/-!
**The parsed `select_videos` returns `choose`**, for every pool, every feed above and all three switches.

The sort is the one that `slice::sort_by` documents (`StableSort`). `f64::total_cmp` is taken to be a total preorder (`TotalLaws`), which `TopKSelection.total64` proves for
the binary64 model. Nothing is asked of the other arithmetic.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof (Late encs)
open TopKProof (TotalLaws eq_of_both)
variable {F : Type}

/-! ## The order -/

section
variable {fm : FloatModel F} (T : TotalLaws fm) (score : Late F → F)
include T
theorem order_swap (a b : Clip F) : order fm score b a = (order fm score a b).swap := by
  simp only [order]
  rw [T.swap (score b.post) (score a.post), T.swap (b.opened fm) (a.opened fm)]
  cases fm.total (score b.post) (score a.post) <;> simp

theorem order_trans (a b c : Clip F) (h1 : (order fm score a b != .gt) = true) (h2 : (order fm score b c != .gt) = true) : (order fm score a c != .gt) = true := by
  have key : ∀ x y : Clip F, (order fm score x y != .gt) = true → (fm.total (score y.post) (score x.post) != .gt) = true := by
    intro x y h
    simp only [order] at h
    split at h
    · rename_i e; rw [e]; rfl
    · exact h
  have k1 := key _ _ h1
  have k2 := key _ _ h2
  have k := T.trans _ _ _ k2 k1
  have up : ∀ x y : Clip F, fm.total (score y.post) (score x.post) = .eq → (fm.total (score x.post) (score y.post) != .gt) = true := by
    intro x y h; rw [T.swap (score y.post) (score x.post), h]; rfl
  by_cases e : fm.total (score c.post) (score a.post) = .eq
  · have e1 : fm.total (score b.post) (score a.post) = .eq := eq_of_both T k1 (T.trans _ _ _ (up _ _ e) k2)
    have e2 : fm.total (score c.post) (score b.post) = .eq := eq_of_both T k2 (T.trans _ _ _ k1 (up _ _ e))
    simp only [order, e, e1, e2, ite_true] at *
    exact T.trans _ _ _ h2 h1
  · simp only [order, e, ite_false]; exact k
end

/-! ## The text -/

def eligibleTree : Rs := .mcall (.mcall (.mcall (.var "candidates") "into_iter" .nil .nil) "filter" .nil (.cons (.clos (.cons (.var "candidate") .nil)
  (.and (.call (.var "is_carousel_video") (.cons (.var "candidate") .nil)) (.call (.var "is_vertical") (.cons (.var "candidate") .nil)))) .nil)) "collect" .nil .nil
def rankTree : Rs := .mcall (.var "scoring") "rank" .nil (.cons (.var "a") (.cons (.var "b") .nil))
def sortTree : Rs := .mcall (.var "videos") "sort_by" .nil (.cons (.clos (.cons (.var "a") (.cons (.var "b") .nil)) rankTree) .nil)
def distinctTree : Rs := .call (.var "take_distinct") (.cons (.var "videos") (.cons (.var "main_feed") (.cons (.var "dedupe_by_author") (.cons (.var "semantic_id_dedupe_levels")
  (.cons (.var "embedding_dedupe_threshold") .nil)))))
def fewTree : Rs := .bin "<" (.mcall (.var "videos") "len" .nil .nil) (.path "VIDEO_CAROUSEL_MIN_VIDEOS")
def newVec : Rs := .call (.var "Vec::new") .nil
def cloneTree : Rs := .mcall (.mcall (.mcall (.var "videos") "into_iter" .nil .nil) "cloned" .nil .nil) "collect" .nil .nil
def endTree : Rs := guardTree fewTree (.blk (.cons (.semi (.ret newVec)) .nil)) (.cons cloneTree .nil)
def selectBody : Rs := .blk
  (.cons (.letS (.bindMut "videos") (.ty "Vec" (.cons postRef .nil)) eligibleTree .nil) (.cons (.semi sortTree) (bindTo "videos" distinctTree endTree)))
def selectParams : Rs := .cons (.param (.var "candidates") (.ty "impl" (.cons (.ty "IntoIterator" (.cons postRef .nil)) .nil)))
  (.cons (.param (.var "main_feed") (.addr (.arr (.cons (.ty "PostCandidate" .nil) .nil)))) (.cons (.param (.var "scoring") (.addr (.ty "CarouselScoring" .nil))) switches))

/-- **The published text.** -/
theorem select_shape : Src.selectVideos = .fn "select_videos" selectParams (.ty "Vec" (.cons (.ty "PostCandidate" .nil) .nil)) selectBody := by kernel_rfl

/-! ## The body -/

section
variable (P : Parts F) (sv : Val F) (g : Rule F) (above : List (Late F)) (pool : List (Clip F))

def inSelect : Ctx F := { P.ctx with clos := [], self := "Self" }
/-- The arguments of `select_videos` as variables. -/
def asked : Env F := [("embedding_dedupe_threshold", optV .flt g.threshold), ("semantic_id_dedupe_levels", usz g.levels), ("dedupe_by_author", .bool g.byAuthor), ("scoring", sv),
  ("main_feed", encs above), ("candidates", .list (pool.map Clip.enc))]
/-- With a list of videos. -/
def holding (vs : List (Clip F)) : Env F := ("videos", .list (vs.map Clip.enc)) :: asked sv g above pool

theorem eligible_run : eval (inSelect P) eligibleTree (asked sv g above pool) = .ok (.list ((pool.filter (shown P.fm)).map Clip.enc)) (asked sv g above pool) := by
  refine collect_run (by kernel_rfl) (filter_run Clip.enc pool (shown P.fm) (fun c => [("candidate", c.enc)]) (by kernel_rfl) (by kernel_rfl)
    (into_run (by kernel_rfl) (var_run (l := 0) (v := .list (pool.map Clip.enc)) (by kernel_rfl))) (fun _ => by kernel_rfl) fun c _ => ?_)
  refine and_run (x := c.eligible) (y := c.vertical P.fm) ?_ fun _ => ?_
  · exact Eq.trans (call_run (f := TopKProof.isVideoFn P.fm) (by kernel_rfl) (by kernel_rfl) (args_var (l := 6) (v := c.enc) (by kernel_rfl) (args_nil _))) (video_run P.fm c _)
  · exact Eq.trans (call_run (f := verticalFn P.fm) (by kernel_rfl) (by kernel_rfl) (args_var (l := 6) (v := c.enc) (by kernel_rfl) (args_nil _))) (vertical_run P.fm c _)

variable {P sv} {score : Late F → F} (h : Scores P sv score)
include h

/-- What the comparator of the sort returns for two posts. -/
theorem compare_run (s : Env F) {l : Nat} (at_ : find "scoring" s = some (l, sv)) (a b : Clip F) :
    cmpOf (clo (inSelect P) (.cons (.var "a") (.cons (.var "b") .nil)) rankTree) s a.enc b.enc = some (order P.fm score a b) := by
  have r : clo (inSelect P) (.cons (.var "a") (.cons (.var "b") .nil)) rankTree [a.enc, b.enc] s = .ok (ordV (order P.fm score a b)) s := by
    refine clo_run [("b", b.enc), ("a", a.enc)] (by kernel_rfl) ?_
    exact Eq.trans (meth_run (f := P.rank) (v := sv) (w := sv) (by kernel_rfl) (var_run (l := l) (Eq.trans (by kernel_rfl) at_))
      (args_var (l := s.length) (v := a.enc) (by kernel_rfl) (args_var (l := s.length + 1) (v := b.enc) (by kernel_rfl) (args_nil _))) (rd_of h.value)) (rank_run h a b _)
  unfold cmpOf
  rw [r]
  exact toOrd_ordV _

theorem sort_run (hS : StableSort P.stable) (T : TotalLaws P.fm) (vs : List (Clip F)) : eval (inSelect P) sortTree (holding sv g above pool vs) =
    .ok .unit (holding sv g above pool (vs.mergeSort fun a b => order P.fm score a b != .gt)) := by
  have cmp := compare_run h (holding sv g above pool vs) (l := 2) (by kernel_rfl)
  have total := totalOn_map Clip.enc _ (order P.fm score) cmp (order_swap T score) (order_trans T score) vs
  have sorted := hS.sorts _ _ total
  rw [map_mergeSort_of Clip.enc _ (order P.fm score) cmp] at sorted
  have ha : args (inSelect P) (.cons (.clos (.cons (.var "a") (.cons (.var "b") .nil)) rankTree) .nil) (holding sv g above pool vs) =
      .ok [.fn true (clo (inSelect P) (.cons (.var "a") (.cons (.var "b") .nil)) rankTree)] (holding sv g above pool vs) := by
    rw [args_clos (args_nil _)]
    kernel_rfl
  refine Eq.trans (mut_run (f := sortMeth P.fm P.stable) (l := 6) (v := .list (vs.map Clip.enc)) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) rfl ha) ?_
  rw [sortMeth_run P.fm P.stable _ Clip.enc (order P.fm score) vs 6 [] (holding sv g above pool vs) cmp (by kernel_rfl), sorted]
  kernel_rfl

/-- The body returns early if fewer than three are left. -/
theorem select_body (hS : StableSort P.stable) (T : TotalLaws P.fm) :
    eval (inSelect P) selectBody (asked sv g above pool) = .ok (.list ((choose P.fm P.root g above score pool).map Clip.enc)) (asked sv g above pool) ∨
    eval (inSelect P) selectBody (asked sv g above pool) = .ret (.list ((choose P.fm P.root g above score pool).map Clip.enc)) (asked sv g above pool) := by
  let best := ranked P.fm score pool
  let kept := distinct P.fm P.root g above best
  let end_ : Env F := ("videos", .list (kept.map Clip.enc)) :: holding sv g above pool best
  have taken : eval (inSelect P) distinctTree (holding sv g above pool best) = .ok (.list (kept.map Clip.enc)) (holding sv g above pool best) :=
    Eq.trans (call_run (f := takeFn P.fm P.root) (by kernel_rfl) (by kernel_rfl) (args_var (l := 6) (v := .list (best.map Clip.enc)) (by kernel_rfl)
      (args_var (l := 1) (v := encs above) (by kernel_rfl) (args_var (l := 3) (v := .bool g.byAuthor) (by kernel_rfl) (args_var (l := 4) (v := usz g.levels) (by kernel_rfl)
      (args_var (l := 5) (v := optV .flt g.threshold) (by kernel_rfl) (args_nil _))))))) (take_run P.fm P.root g above best _)
  have start : eval (inSelect P) selectBody (asked sv g above pool) = Res.pop (asked sv g above pool).length (stmts (inSelect P) endTree end_) := by
    refine Eq.trans (blk_run _ _) (congrArg (Res.pop _) ?_)
    refine Eq.trans (let_mut (w := .list ((pool.filter (shown P.fm)).map Clip.enc)) (eligible_run P sv g above pool) (by kernel_rfl)) ?_
    refine Eq.trans (semi_run (sort_run g above pool h hS T (pool.filter (shown P.fm)))) ?_
    exact let_var (w := .list (kept.map Clip.enc)) taken (by kernel_rfl)
  have few : eval (inSelect P) fewTree end_ = .ok (.bool (decide (kept.length < least))) end_ := by
    refine Eq.trans (bin_run (x := usz (kept.map Clip.enc).length) (y := usz least) (len_run (by kernel_rfl) (var_run (l := 7) (v := .list (kept.map Clip.enc)) (by kernel_rfl)))
      (path_run (by decide) (by kernel_rfl)) (rd_usz _ _ _) (rd_usz _ _ _)) ?_
    rw [List.length_map]
    exact lt_run _ _ _ _
  have back : popTo (asked sv g above pool).length end_ = asked sv g above pool := by kernel_rfl
  have what : choose P.fm P.root g above score pool = if kept.length < least then [] else kept := rfl
  rw [start, what]
  by_cases small : kept.length < least
  · rw [decide_eq_true small] at few
    rw [ite_eq_left small]
    have none_ : eval (inSelect P) newVec end_ = .ok (.list []) end_ := by kernel_rfl
    exact .inr (Eq.trans (congrArg (Res.pop _) (guard_ret few none_)) (congrArg (Res.ret (Val.list [])) back))
  · rw [decide_eq_false small] at few
    rw [ite_eq_right small]
    have clones : stmts (inSelect P) (.cons cloneTree .nil) end_ = .ok (.list (kept.map Clip.enc)) end_ :=
      Eq.trans (last_run (e := cloneTree) (by intro _ _ _ _ h; cases h) _)
        (collect_run (by kernel_rfl) (cloned_run (by kernel_rfl) (into_run (by kernel_rfl) (var_run (l := 7) (v := .list (kept.map Clip.enc)) (by kernel_rfl)))))
    exact .inl (Eq.trans (congrArg (Res.pop _) (Eq.trans (guard_skip few (popTo_self _)) clones)) (congrArg (Res.ok (Val.list (kept.map Clip.enc))) back))
end

/-! ## The function -/

section
variable (fm : FloatModel F) (sv : Val F) (g : Rule F) (above : List (Late F)) (pool : List (Clip F)) (s : Env F)
/-- The arguments in the order of the parameters. -/
def request : List (Arg F) := [.val (.list (pool.map Clip.enc)), .val (encs above), .val sv, .val (.bool g.byAuthor), .val (usz g.levels), .val (optV .flt g.threshold)]
def named : List (String × Val F) := [("candidates", .list (pool.map Clip.enc)), ("main_feed", encs above), ("scoring", sv), ("dedupe_by_author", .bool g.byAuthor),
  ("semantic_id_dedupe_levels", usz g.levels), ("embedding_dedupe_threshold", optV .flt g.threshold)]
theorem select_frame (h : isRef sv = false) : frame fm s selectParams (request sv g above pool) = some (named sv g above pool, []) := by
  unfold request named
  cases sv with
  | ref l p => exact absurd (show true = false from h) (by decide)
  | closure c => exact absurd (show true = false from h) (by decide)
  | int t n => cases t <;> cases g.threshold <;> kernel_rfl
  | _ => cases g.threshold <;> kernel_rfl
theorem select_out (callee : Env F) (h : isRef sv = false) : copyOut fm callee 0 selectParams (request sv g above pool) s = some s := by
  unfold request
  cases sv with
  | ref l p => exact absurd (show true = false from h) (by decide)
  | closure c => exact absurd (show true = false from h) (by decide)
  | _ => cases g.threshold <;> kernel_rfl
end

/-- **The parsed `select_videos`**: the videos that may be shown, best first, less each that clashes with the feed above or with one kept before it, at most five, and none if
fewer than three are left. -/
theorem select_run {P : Parts F} {sv : Val F} {score : Late F → F} (h : Scores P sv score) (hS : StableSort P.stable) (T : TotalLaws P.fm) (g : Rule F) (above : List (Late F))
    (pool : List (Clip F)) (s : Env F) : P.select [.val (.list (pool.map Clip.enc)), .val (encs above), .val sv, .val (.bool g.byAuthor), .val (usz g.levels),
      .val (optV .flt g.threshold)] s = .ok (.list ((choose P.fm P.root g above score pool).map Clip.enc)) s := by
  show callFn P.ctx "Self" Src.selectVideos (request sv g above pool) s = _
  rw [select_shape]
  refine Eq.trans (callFn_run (G := P.ctx) (self := "Self") (e := named sv g above pool) (s' := asked sv g above pool) (v := .list ((choose P.fm P.root g above score pool).map Clip.enc))
    (by kernel_rfl) (select_frame P.fm sv g above pool s h.value) (select_body g above pool h hS T) (select_out P.fm sv g above pool s _ h.value)) ?_
  kernel_rfl

end CarouselSelectionProof
