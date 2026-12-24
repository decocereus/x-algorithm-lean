import CarouselSelectionProof.Leaves

/-!
The parsed `take_distinct` keeps what `distinct` says, for any list of posts, any posts above and any switches.

The trees below are those of the published text. `take_shape` is an equation between them and the parsed item, so a change of the text breaks it.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof (Late encs md5Fn md5_run)
variable {F : Type}

/-! ## The text -/

def skipTree : Rs := .blk (.cons (.semi .cont) .nil)
def fullTree : Rs := .bin "==" (.mcall (.var "kept") "len" .nil .nil) (.path "VIDEO_CAROUSEL_MAX_VIDEOS")
def copiedTree : Rs := .or
  (.mcall (.field (.var "video") "video_media_id") "is_some_and" .nil (.cons (.clos (.cons (.var "id") .nil) (.mcall (.var "media_ids") "contains" .nil (.cons (.addr (.var "id")) .nil))) .nil))
  (.mcall (.call (.var "md5_hashes") (.cons (.var "video") .nil)) "any" .nil (.cons (.clos (.cons (.var "hash") .nil) (.mcall (.var "hashes") "contains" .nil (.cons (.var "hash") .nil))) .nil))
def authoredTree : Rs := .and (.var "dedupe_by_author") (.mcall (.var "authors") "contains" .nil (.cons (.addr (.var "author")) .nil))
def codedTree : Rs := .mcall (.var "prefix") "is_some_and" .nil (.cons (.clos (.cons (.var "prefix") .nil) (.mcall (.var "prefixes") "contains" .nil (.cons (.var "prefix") .nil))) .nil)
def somePat (p : Rs) : Rs := .call (.path "Some") (.cons p .nil)
def pickTree : Rs := .mtch (.tup (.cons (.var "embedding_dedupe_threshold") (.cons (.addr (.field (.var "video") "video_embedding")) .nil)))
  (.cons (.arm (.tup (.cons (somePat .wild) (.cons (somePat (.var "embedding")) .nil))) (.mcall (.field (.var "video") "quoted_tweet_id") "is_none" .nil .nil)
    (.blk (.cons (somePat (.mcall (.var "embedding") "as_slice" .nil .nil)) .nil))) (.cons (.arm .wild .nil (.path "None")) .nil))
def nearTree : Rs := .mcall (.mcall (.var "embeddings") "iter" .nil .nil) "any" .nil
  (.cons (.clos (.cons (.var "picked") .nil) (.bin ">=" (.call (.var "cosine_similarity") (.cons (.var "picked") (.cons (.var "embedding") .nil))) (.var "threshold"))) .nil)
def closeTree : Rs := .and (.letc (.tup (.cons (somePat (.var "threshold")) (.cons (somePat (.var "embedding")) .nil))) (.tup (.cons (.var "embedding_dedupe_threshold") (.cons (.var "embedding") .nil)))) nearTree

def keepTree : Rs :=
  .cons (.semi (.mcall (.var "authors") "insert" .nil (.cons (.var "author") .nil)))
  (.cons (.semi (.mcall (.var "prefixes") "extend" .nil (.cons (.var "prefix") .nil)))
  (.cons (.semi (.mcall (.var "embeddings") "extend" .nil (.cons (.var "embedding") .nil)))
  (.cons (.semi (.mcall (.var "media_ids") "extend" .nil (.cons (.field (.var "video") "video_media_id") .nil)))
  (.cons (.semi (.mcall (.var "hashes") "extend" .nil (.cons (.call (.var "md5_hashes") (.cons (.var "video") .nil)) .nil)))
  (.cons (.semi (.mcall (.var "kept") "push" .nil (.cons (.var "video") .nil))) .nil)))))
def guardTree (c x t : Rs) : Rs := .cons (.ite c x (.tup .nil)) t
def bindTo (n : String) (i t : Rs) : Rs := .cons (.letS (.var n) .nil i .nil) t
def turnTree : Rs := .blk
  (guardTree fullTree (.blk (.cons (.semi .brk) .nil))
  (guardTree copiedTree skipTree
  (bindTo "author" (.mcall (.var "video") "get_original_author_id" .nil .nil)
  (guardTree authoredTree skipTree
  (bindTo "prefix" (.mcall (.var "video") "semantic_id_prefix" .nil (.cons (.var "semantic_id_dedupe_levels") .nil))
  (guardTree codedTree skipTree
  (bindTo "embedding" pickTree
  (guardTree closeTree skipTree keepTree))))))))

def newSet : Rs := .call (.var "HashSet::new") .nil
def aboveIds : Rs := .mcall (.mcall (.mcall (.var "main_feed") "iter" .nil .nil) "filter_map" .nil
  (.cons (.clos (.cons (.var "post") .nil) (.field (.var "post") "video_media_id")) .nil)) "collect" .nil .nil
def aboveHashes : Rs := .mcall (.mcall (.mcall (.var "main_feed") "iter" .nil .nil) "flat_map" .nil (.cons (.var "md5_hashes") .nil)) "collect" .nil .nil
def postRef : Rs := .addr (.ty "PostCandidate" .nil)
def sliceOf (n : String) : Rs := .addr (.arr (.cons (.ty n .nil) .nil))
def loopTree : Rs := .cons (.forE (.var "video") (.var "ranked") turnTree) (.cons (.var "kept") .nil)
def takeBody : Rs := .blk
  (.cons (.letS (.bindMut "authors") .nil newSet .nil)
  (.cons (.letS (.bindMut "prefixes") (.ty "HashSet" (.cons (sliceOf "i32") .nil)) newSet .nil)
  (.cons (.letS (.bindMut "embeddings") (.ty "Vec" (.cons (sliceOf "f32") .nil)) (.call (.var "Vec::new") .nil) .nil)
  (.cons (.letS (.bindMut "media_ids") (.ty "HashSet" (.cons (.ty "u64" .nil) .nil)) aboveIds .nil)
  (.cons (.letS (.bindMut "hashes") (.ty "HashSet" (.cons (.addr (.ty "str" .nil)) .nil)) aboveHashes .nil)
  (.cons (.letS (.bindMut "kept") .nil (.call (.var "Vec::with_capacity") (.cons (.path "VIDEO_CAROUSEL_MAX_VIDEOS") .nil)) .nil)
  loopTree))))))
/-- The three switches, as parameters. -/
def switches : Rs := .cons (.param (.var "dedupe_by_author") (.ty "bool" .nil)) (.cons (.param (.var "semantic_id_dedupe_levels") (.ty "usize" .nil))
  (.cons (.param (.var "embedding_dedupe_threshold") (.ty "Option" (.cons (.ty "f64" .nil) .nil))) .nil))
def takeParams : Rs := .cons (.param (.var "ranked") (.ty "Vec" (.cons postRef .nil))) (.cons (.param (.var "main_feed") (.addr (.arr (.cons (.ty "PostCandidate" .nil) .nil)))) switches)

/-- **The published text.** -/
theorem take_shape : Src.takeDistinct = .fn "take_distinct" takeParams (.ty "Vec" (.cons postRef .nil)) takeBody := by kernel_rfl

/-! ## The variables -/

section
variable (fm : FloatModel F) (root : F → F)

def inTake : Ctx F := { takeCtx fm root with clos := [], self := "Self" }

/-- The arguments of `take_distinct` as variables. -/
def given (g : Rule F) (above : List (Late F)) (vs : List (Clip F)) : Env F :=
  [("embedding_dedupe_threshold", optV .flt g.threshold), ("semantic_id_dedupe_levels", usz g.levels), ("dedupe_by_author", .bool g.byAuthor), ("main_feed", encs above),
    ("ranked", .list (vs.map Clip.enc))]
/-- All variables outside the loop: what was seen so far of authors, prefixes, embeddings, media ids and hashes, and the videos kept. -/
def vars (g : Rule F) (above : List (Late F)) (vs : List (Clip F)) (as : List Nat) (ps : List (List Int)) (es : List (List F)) (ms : List Nat) (hs : List String)
    (ks : List (Clip F)) : Env F :=
  ("kept", .list (ks.map Clip.enc)) :: ("hashes", .set (hs.map .str)) :: ("media_ids", .set (ms.map u64)) :: ("embeddings", .list (es.map vectorV)) ::
    ("prefixes", .set (ps.map codesV)) :: ("authors", .set (as.map u64)) :: given g above vs
/-- The variables of one turn, from the first to the last. -/
def video (v : Clip F) (s : Env F) : Env F := ("video", v.enc) :: s
def author (v : Clip F) (s : Env F) : Env F := ("author", u64 v.author) :: video v s
def code (g : Rule F) (v : Clip F) (s : Env F) : Env F := ("prefix", optV codesV (v.code g.levels)) :: author v s
def locals (g : Rule F) (v : Clip F) (s : Env F) : Env F := ("embedding", optV vectorV (v.vector g.threshold)) :: code g v s

/-! ## The tests -/

section
variable (g : Rule F) (above : List (Late F)) (vs : List (Clip F)) (as : List Nat) (ps : List (List Int)) (es : List (List F)) (ms : List Nat) (hs : List String) (ks : List (Clip F)) (v : Clip F)

theorem full_run : eval (inTake fm root) fullTree (video v (vars g above vs as ps es ms hs ks)) =
    .ok (.bool (decide (ks.length = most))) (video v (vars g above vs as ps es ms hs ks)) := by
  refine Eq.trans (bin_run (x := usz (ks.map Clip.enc).length) (y := usz most) (len_run (by kernel_rfl) (var_run (l := 10) (v := .list (ks.map Clip.enc)) (by kernel_rfl)))
    (path_run (by decide) (by kernel_rfl)) (rd_usz _ _ _) (rd_usz _ _ _)) ?_
  rw [List.length_map]
  exact eq_run _ _ _ _

theorem copied_run : eval (inTake fm root) copiedTree (video v (vars g above vs as ps es ms hs ks)) =
    .ok (.bool (copied ms hs v)) (video v (vars g above vs as ps es ms hs ks)) := by
  refine or_run (x := v.post.facts.media.any (used ms)) (y := v.post.md5s.any (used hs)) ?_ fun _ => ?_
  · refine someAnd_run u64 v.post.facts.media (used ms) (fun n => [("id", u64 n)]) (by kernel_rfl)
      (field_run (var_run (l := 11) (v := v.enc) (by kernel_rfl)) (clip_rd v _ _) (clip_media v)) (fun _ => by kernel_rfl) fun n _ => ?_
    exact contains_run (l := 8) (vs := ms.map u64) (k := u64 n) (by kernel_rfl) (by kernel_rfl)
      (args_val (by intro _ h; cases h) (by intro _ _ h; cases h) (Eq.trans (addr_run _) (var_run (l := 12) (v := u64 n) (by kernel_rfl))) (args_nil _))
      (hasKey_map _ u64 (key_nat _) ms n)
  · refine any_run .str v.post.md5s (used hs) (fun h => [("hash", .str h)]) (by kernel_rfl)
      (Eq.trans (call_run (f := md5Fn fm) (by kernel_rfl) (by kernel_rfl) (args_var (l := 11) (v := v.enc) (by kernel_rfl) (args_nil _))) (md5_run fm v.post _))
      (fun _ => by kernel_rfl) fun h _ => ?_
    exact contains_run (l := 9) (vs := hs.map .str) (k := .str h) (by kernel_rfl) (by kernel_rfl) (args_var (l := 12) (v := .str h) (by kernel_rfl) (args_nil _))
      (hasKey_map _ .str (key_str _) hs h)

theorem authored_run : eval (inTake fm root) authoredTree (author v (vars g above vs as ps es ms hs ks)) =
    .ok (.bool (authored g as v)) (author v (vars g above vs as ps es ms hs ks)) := by
  refine and_run (x := g.byAuthor) (y := used as v.author) (var_run (l := 2) (v := .bool g.byAuthor) (by kernel_rfl)) fun _ => ?_
  exact contains_run (l := 5) (vs := as.map u64) (k := u64 v.author) (by kernel_rfl) (by kernel_rfl)
    (args_val (by intro _ h; cases h) (by intro _ _ h; cases h) (Eq.trans (addr_run _) (var_run (l := 12) (v := u64 v.author) (by kernel_rfl))) (args_nil _))
    (hasKey_map _ u64 (key_nat _) as v.author)

theorem coded_run : eval (inTake fm root) codedTree (code g v (vars g above vs as ps es ms hs ks)) =
    .ok (.bool (coded g ps v)) (code g v (vars g above vs as ps es ms hs ks)) := by
  refine someAnd_run codesV (v.code g.levels) (used ps) (fun k => [("prefix", codesV k)]) (by kernel_rfl)
    (var_run (l := 13) (v := optV codesV (v.code g.levels)) (by kernel_rfl)) (fun _ => by kernel_rfl) fun k _ => ?_
  exact contains_run (l := 6) (vs := ps.map codesV) (k := codesV k) (by kernel_rfl) (by kernel_rfl) (args_var (l := 14) (v := codesV k) (by kernel_rfl) (args_nil _))
    (hasKey_map _ codesV (key_code _) ps k)
end

/-! ## The embedding -/

section
variable {G : Ctx F} {s : Env F} {w : Val F}
theorem mtch_run {e as : Rs} (h : eval G e s = .ok w s) : eval G (.mtch e as) s = arms G as w s := by
  have e1 : eval G (.mtch e as) s = (eval G e s).bind fun v s => arms G as v s := by first | rfl | (simp only [eval]; done)
  rw [e1, h, bind_ok]
theorem arm_no {p g b t : Rs} (h : bindPat G.fm s p w = some none) : arms G (.cons (.arm p g b) t) w s = arms G t w s := by
  first | (simp only [arms, h]; done) | (simp [arms, h]; done)
theorem arm_if {p g b t : Rs} {x : Bool} (bs : Env F) (hg : g ≠ .nil) (h : bindPat G.fm s p w = some (some bs)) (hx : eval G g (bs ++ s) = .ok (.bool x) (bs ++ s)) :
    arms G (.cons (.arm p g b) t) w s = if x then Res.pop s.length (eval G b (bs ++ s)) else arms G t w s := by
  have e : arms G (.cons (.arm p g b) t) w s = (eval G g (bs ++ s)).bind fun x s' => (asBool x s').bind fun x s' =>
      if x then Res.pop s.length (eval G b s') else arms G t w (popTo s.length s') := by
    cases g <;> first | exact (hg rfl).elim | (simp only [arms, h]; done) | (simp [arms, h]; done)
  rw [e, hx]
  simp only [bind_ok, asBool, popTo_append]
theorem arm_none : arms G (.cons (.arm .wild .nil (.path "None")) .nil) w s = .ok .none s := by
  have e : arms G (.cons (.arm .wild .nil (.path "None")) .nil) w s = Res.pop s.length (.ok .none s) := by kernel_rfl
  rw [e]; simp only [Res.pop, popTo_self]
end

/-- What the `match` binds: the embedding if there is a threshold and the post quotes none. -/
theorem pick_run (g : Rule F) (v : Clip F) (s : Env F) {l m : Nat} (h1 : find "embedding_dedupe_threshold" s = some (l, optV .flt g.threshold)) (h2 : find "video" s = some (m, v.enc)) :
    eval (inTake fm root) pickTree s = .ok (optV vectorV (v.vector g.threshold)) s := by
  have pair : eval (inTake fm root) (.tup (.cons (.var "embedding_dedupe_threshold") (.cons (.addr (.field (.var "video") "video_embedding")) .nil))) s =
      .ok (.tup [optV .flt g.threshold, optV vectorV v.more.vector]) s :=
    tup_run (args_var h1 (args_val (by intro _ h; cases h) (by intro _ _ h; cases h) (Eq.trans (addr_run _) (field_run (var_run h2) (clip_rd v _ _) (clip_vector v))) (args_nil _))) rfl
  unfold pickTree
  rw [mtch_run pair]
  unfold Clip.vector
  cases g.threshold with
  | none =>
    rw [arm_no (by cases v.more.vector <;> kernel_rfl), arm_none]
    rfl
  | some t =>
    cases hv : v.more.vector with
    | none =>
      rw [arm_no (by kernel_rfl), arm_none]
      cases v.more.quoted.isNone <;> rfl
    | some e =>
      have quotes : eval (inTake fm root) (.mcall (.field (.var "video") "quoted_tweet_id") "is_none" .nil .nil) ([("embedding", vectorV e)] ++ s) =
          .ok (.bool v.more.quoted.isNone) ([("embedding", vectorV e)] ++ s) := by
        refine Eq.trans (lib_run M.isNone (v := optV u64 v.more.quoted) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)
          (field_run (var_run (l := m) (v := v.enc) (Eq.trans (by kernel_rfl) h2)) (clip_rd v _ _) (clip_quotes v)) (args_nil _) (rd_optV _ _ _ _) (by kernel_rfl)) ?_
        cases v.more.quoted <;> rfl
      rw [arm_if [("embedding", vectorV e)] (by intro h; cases h) (by kernel_rfl) quotes, arm_none]
      cases v.more.quoted.isNone with
      | false => rfl
      | true =>
        have body : eval (inTake fm root) (.blk (.cons (somePat (.mcall (.var "embedding") "as_slice" .nil .nil)) .nil)) ([("embedding", vectorV e)] ++ s) =
            .ok (.some (vectorV e)) ([("embedding", vectorV e)] ++ s) := blk_last (by intro _ _ _ _ h; cases h) (by kernel_rfl)
        rw [body]
        exact congrArg (Res.ok (Val.some (vectorV e))) (pop_one _ s)

/-- The last test. The names that its `let` binds are gone after the `if`. -/
theorem close_run (t : Option F) (es : List (List F)) (o : Option (List F)) (s : Env F) {l m n : Nat} (h1 : find "embedding_dedupe_threshold" s = some (l, optV .flt t))
    (h2 : find "embedding" s = some (m, optV vectorV o)) (h3 : find "embeddings" s = some (n, .list (es.map vectorV))) :
    ∃ s', eval (inTake fm root) closeTree s = .ok (.bool (close fm root t es o)) s' ∧ popTo s.length s' = s := by
  have pair : eval (inTake fm root) (.tup (.cons (.var "embedding_dedupe_threshold") (.cons (.var "embedding") .nil))) s = .ok (.tup [optV .flt t, optV vectorV o]) s :=
    tup_run (args_var h1 (args_var h2 (args_nil _))) rfl
  cases t with
  | none => exact ⟨s, and_run (x := false) (y := false) (letc_no pair (by cases o <;> kernel_rfl)) (fun h => by cases h), popTo_self s⟩
  | some t =>
    cases o with
    | none => exact ⟨s, and_run (x := false) (y := false) (letc_no pair (by kernel_rfl)) (fun h => by cases h), popTo_self s⟩
    | some e =>
      let u : Env F := [("embedding", vectorV e), ("threshold", .flt t)] ++ s
      have near : eval (inTake fm root) nearTree u = .ok (.bool (es.any fun k => fm.le t (cosine fm root k e))) u := by
        refine any_run vectorV es (fun k => fm.le t (cosine fm root k e)) (fun k => [("picked", vectorV k)]) (by kernel_rfl)
          (iter_run (by kernel_rfl) (var_run (l := n) (v := .list (es.map vectorV)) (Eq.trans (by kernel_rfl) h3))) (fun _ => by kernel_rfl) fun k _ => ?_
        refine Eq.trans (bin_run (x := .flt (cosine fm root k e)) (y := .flt t)
          (Eq.trans (call_run (f := cosineFn fm root) (by kernel_rfl) (by kernel_rfl)
            (args_var (l := s.length + 2) (v := vectorV k) (by kernel_rfl) (args_var (l := s.length + 1) (v := vectorV e) (by kernel_rfl) (args_nil _)))) (cosine_run fm root k e _))
          (var_run (l := s.length) (v := .flt t) (by kernel_rfl)) rfl rfl) ?_
        kernel_rfl
      exact ⟨u, and_run (x := true) (y := es.any fun k => fm.le t (cosine fm root k e))
        (letc_run [("embedding", vectorV e), ("threshold", .flt t)] pair (by kernel_rfl)) (fun _ => near), pop_two _ _ s⟩

/-! ## One turn -/

section
variable (g : Rule F) (above : List (Late F)) (vs : List (Clip F)) (as : List Nat) (ps : List (List Int)) (es : List (List F)) (ms : List Nat) (hs : List String) (ks : List (Clip F)) (v : Clip F)

/-- A video that passed the tests is put in all six. -/
theorem keep_run : stmts (inTake fm root) keepTree (locals g v (vars g above vs as ps es ms hs ks)) =
    .ok .unit (locals g v (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) (es ++ (v.vector g.threshold).toList) (ms ++ v.post.facts.media.toList) (hs ++ v.post.md5s)
      (ks ++ [v]))) := by
  unfold keepTree
  rw [semi_run (s' := locals g v (vars g above vs (as ++ [v.author]) ps es ms hs ks))
    (insert_run (l := 5) (vs := as.map u64) (us := (as ++ [v.author]).map u64) (k := u64 v.author) (b := used as v.author) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
      (args_var (l := 12) (v := u64 v.author) (by kernel_rfl) (args_nil _)) (hasKey_map _ u64 (key_nat _) as v.author) (snoc_map u64 as v.author) (by kernel_rfl))]
  rw [semi_run (s' := locals g v (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) es ms hs ks))
    (extend_run (l := 6) (v := .set (ps.map codesV)) (w := optV codesV (v.code g.levels)) (u := .set ((ps ++ (v.code g.levels).toList).map codesV)) (by kernel_rfl) (by kernel_rfl) rfl
      (by kernel_rfl) (args_var (l := 13) (v := optV codesV (v.code g.levels)) (by kernel_rfl) (args_nil _)) (iterOf_optV _ _ _ _) (addAll_set codesV ps _) (by kernel_rfl))]
  rw [semi_run (s' := locals g v (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) (es ++ (v.vector g.threshold).toList) ms hs ks))
    (extend_run (l := 7) (v := .list (es.map vectorV)) (w := optV vectorV (v.vector g.threshold)) (u := .list ((es ++ (v.vector g.threshold).toList).map vectorV)) (by kernel_rfl)
      (by kernel_rfl) rfl (by kernel_rfl) (args_var (l := 14) (v := optV vectorV (v.vector g.threshold)) (by kernel_rfl) (args_nil _)) (iterOf_optV _ _ _ _) (addAll_list vectorV es _)
      (by kernel_rfl))]
  rw [semi_run (s' := locals g v (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) (es ++ (v.vector g.threshold).toList) (ms ++ v.post.facts.media.toList) hs ks))
    (extend_run (l := 8) (v := .set (ms.map u64)) (w := optV u64 v.post.facts.media) (u := .set ((ms ++ v.post.facts.media.toList).map u64)) (by kernel_rfl) (by kernel_rfl) rfl
      (by kernel_rfl) (args_val (by intro _ h; cases h) (by intro _ _ h; cases h)
        (field_run (var_run (l := 11) (v := v.enc) (by kernel_rfl)) (clip_rd v _ _) (clip_media v)) (args_nil _)) (iterOf_optV _ _ _ _) (addAll_set u64 ms _) (by kernel_rfl))]
  rw [semi_run (s' := locals g v (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) (es ++ (v.vector g.threshold).toList) (ms ++ v.post.facts.media.toList)
      (hs ++ v.post.md5s) ks))
    (extend_run (l := 9) (v := .set (hs.map .str)) (w := .list (v.post.md5s.map .str)) (us := v.post.md5s.map .str) (u := .set ((hs ++ v.post.md5s).map .str)) (by kernel_rfl)
      (by kernel_rfl) rfl (by kernel_rfl) (args_val (by intro _ h; cases h) (by intro _ _ h; cases h)
        (Eq.trans (call_run (f := md5Fn fm) (by kernel_rfl) (by kernel_rfl) (args_var (l := 11) (v := v.enc) (by kernel_rfl) (args_nil _))) (md5_run fm v.post _)) (args_nil _)) rfl
      (addAll_set .str hs _) (by kernel_rfl))]
  exact semi_last (push_run (l := 10) (vs := ks.map Clip.enc) (us := (ks ++ [v]).map Clip.enc) (v := v.enc) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (args_var (l := 11) (v := v.enc) (by kernel_rfl) (args_nil _)) (snoc_map Clip.enc ks v) (by kernel_rfl))

theorem author_let (t : Rs) : stmts (inTake fm root) (bindTo "author" (.mcall (.var "video") "get_original_author_id" .nil .nil) t) (video v (vars g above vs as ps es ms hs ks)) =
    stmts (inTake fm root) t (author v (vars g above vs as ps es ms hs ks)) :=
  let_var (v := u64 v.author) (w := u64 v.author) (Eq.trans (meth_run (f := authorFn fm) (by kernel_rfl) (var_run (l := 11) (v := v.enc) (by kernel_rfl)) (args_nil _) (clip_rd v _ _))
    (author_run fm v _)) (by kernel_rfl)
theorem code_let (t : Rs) : stmts (inTake fm root) (bindTo "prefix" (.mcall (.var "video") "semantic_id_prefix" .nil (.cons (.var "semantic_id_dedupe_levels") .nil)) t)
    (author v (vars g above vs as ps es ms hs ks)) = stmts (inTake fm root) t (code g v (vars g above vs as ps es ms hs ks)) :=
  let_var (v := optV codesV (v.code g.levels)) (w := optV codesV (v.code g.levels)) (Eq.trans (meth_run (f := codeFn fm) (by kernel_rfl) (var_run (l := 11) (v := v.enc) (by kernel_rfl))
    (args_var (l := 3) (v := usz g.levels) (by kernel_rfl) (args_nil _)) (clip_rd v _ _)) (code_run fm g.levels v _)) (by kernel_rfl)
theorem vector_let (t : Rs) : stmts (inTake fm root) (bindTo "embedding" pickTree t) (code g v (vars g above vs as ps es ms hs ks)) =
    stmts (inTake fm root) t (locals g v (vars g above vs as ps es ms hs ks)) :=
  let_var (v := optV vectorV (v.vector g.threshold)) (w := optV vectorV (v.vector g.threshold))
    (pick_run fm root g v (code g v (vars g above vs as ps es ms hs ks)) (l := 4) (m := 11) (by kernel_rfl) (by kernel_rfl)) (by kernel_rfl)

/-- The variables of the turn go away. -/
theorem leave (s : Env F) : popTo s.length (locals g v s) = s := popTo_append [_, _, _, _] s
theorem leave_code (s : Env F) : popTo s.length (code g v s) = s := pop_three _ _ _ s
theorem leave_author (s : Env F) : popTo s.length (author v s) = s := pop_two _ _ s
theorem leave_video (s : Env F) : popTo s.length (video v s) = s := pop_one _ s
theorem two_pops (a : String × Val F) (s : Env F) (x : Res F (Val F)) : Res.pop s.length (Res.pop (a :: s).length x) = Res.pop s.length x := by
  have e : ∀ u : Env F, popTo s.length (popTo (a :: s).length u) = popTo s.length u := by
    intro u
    simp only [popTo, List.length_drop, List.drop_drop, List.length_cons]
    congr 1; omega
  cases x <;> simp only [Res.pop, e]

/-- **One turn of the loop**: stop at five, skip a video that clashes, else keep it and note its author, codes, embedding, media id and hashes. -/
theorem turn_run : turn (inTake fm root) (.var "video") turnTree v.enc (vars g above vs as ps es ms hs ks) =
    if ks.length = most then .brk (vars g above vs as ps es ms hs ks)
    else if copied ms hs v || authored g as v || coded g ps v || close fm root g.threshold es (v.vector g.threshold) then .cont (vars g above vs as ps es ms hs ks)
    else .ok .unit (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) (es ++ (v.vector g.threshold).toList) (ms ++ v.post.facts.media.toList) (hs ++ v.post.md5s) (ks ++ [v])) := by
  have full := full_run fm root g above vs as ps es ms hs ks v
  have copy := copied_run fm root g above vs as ps es ms hs ks v
  have auth := authored_run fm root g above vs as ps es ms hs ks v
  have cod := coded_run fm root g above vs as ps es ms hs ks v
  obtain ⟨s', near, back⟩ := close_run fm root g.threshold es (v.vector g.threshold) (locals g v (vars g above vs as ps es ms hs ks)) (l := 4) (m := 14) (n := 7) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
  have keep := keep_run fm root g above vs as ps es ms hs ks v
  have start : turn (inTake fm root) (.var "video") turnTree v.enc (vars g above vs as ps es ms hs ks) =
      Res.pop (vars g above vs as ps es ms hs ks).length (Res.pop (video v (vars g above vs as ps es ms hs ks)).length
        (stmts (inTake fm root) (guardTree fullTree (.blk (.cons (.semi .brk) .nil)) (guardTree copiedTree skipTree
          (bindTo "author" (.mcall (.var "video") "get_original_author_id" .nil .nil) (guardTree authoredTree skipTree
          (bindTo "prefix" (.mcall (.var "video") "semantic_id_prefix" .nil (.cons (.var "semantic_id_dedupe_levels") .nil)) (guardTree codedTree skipTree
          (bindTo "embedding" pickTree (guardTree closeTree skipTree keepTree))))))))
          (video v (vars g above vs as ps es ms hs ks)))) := by
    refine Eq.trans (b := Res.pop (vars g above vs as ps es ms hs ks).length (eval (inTake fm root) turnTree (video v (vars g above vs as ps es ms hs ks)))) (by kernel_rfl) ?_
    exact congrArg (Res.pop _) (blk_run _ _)
  refine Eq.trans start (Eq.trans (two_pops ("video", v.enc) (vars g above vs as ps es ms hs ks) _) ?_)
  by_cases h0 : ks.length = most
  · rw [ite_eq_left h0]
    rw [decide_eq_true h0] at full
    refine Eq.trans (congrArg (Res.pop _) (guard_brk full (popTo_self _))) ?_
    exact congrArg Res.brk (leave_video v _)
  · rw [ite_eq_right h0]
    rw [decide_eq_false h0] at full
    refine Eq.trans (congrArg (Res.pop _) (guard_skip full (popTo_self _))) ?_
    cases h1 : copied ms hs v with
    | true =>
      rw [h1] at copy
      rw [ite_eq_left (by simp)]
      refine Eq.trans (congrArg (Res.pop _) (guard_cont copy (popTo_self _))) ?_
      exact congrArg Res.cont (leave_video v _)
    | false =>
      rw [h1] at copy
      refine Eq.trans (congrArg (Res.pop _) (Eq.trans (guard_skip copy (popTo_self _)) (author_let fm root g above vs as ps es ms hs ks v _))) ?_
      cases h2 : authored g as v with
      | true =>
        rw [h2] at auth
        rw [ite_eq_left (by simp)]
        refine Eq.trans (congrArg (Res.pop _) (guard_cont auth (popTo_self _))) ?_
        exact congrArg Res.cont (leave_author v _)
      | false =>
        rw [h2] at auth
        refine Eq.trans (congrArg (Res.pop _) (Eq.trans (guard_skip auth (popTo_self _)) (code_let fm root g above vs as ps es ms hs ks v _))) ?_
        cases h3 : coded g ps v with
        | true =>
          rw [h3] at cod
          rw [ite_eq_left (by simp)]
          refine Eq.trans (congrArg (Res.pop _) (guard_cont cod (popTo_self _))) ?_
          exact congrArg Res.cont (leave_code g v _)
        | false =>
          rw [h3] at cod
          refine Eq.trans (congrArg (Res.pop _) (Eq.trans (guard_skip cod (popTo_self _)) (vector_let fm root g above vs as ps es ms hs ks v _))) ?_
          cases h4 : close fm root g.threshold es (v.vector g.threshold) with
          | true =>
            rw [h4] at near
            rw [ite_eq_left (by simp)]
            refine Eq.trans (congrArg (Res.pop _) (guard_cont near back)) ?_
            exact congrArg Res.cont (leave g v _)
          | false =>
            rw [h4] at near
            rw [ite_eq_right (by simp)]
            refine Eq.trans (congrArg (Res.pop _) (Eq.trans (guard_skip near back) keep)) ?_
            exact congrArg (Res.ok Val.unit) (leave g v (vars g above vs (as ++ [v.author]) (ps ++ (v.code g.levels).toList) (es ++ (v.vector g.threshold).toList)
              (ms ++ v.post.facts.media.toList) (hs ++ v.post.md5s) (ks ++ [v])))
end

/-! ## The loop -/

section
variable (g : Rule F) (above : List (Late F)) (vs : List (Clip F))

/-- The variables when the videos `ks` are kept. -/
def state (ks : List (Clip F)) : Env F :=
  vars g above vs (ks.map Clip.author) (ks.filterMap (Clip.code g.levels)) (ks.filterMap (Clip.vector g.threshold)) (mediaOf above ks) (hashesOf above ks) ks

theorem filterMap_snoc {α β : Type} (f : α → Option β) (xs : List α) (x : α) : (xs ++ [x]).filterMap f = xs.filterMap f ++ (f x).toList := by
  rw [List.filterMap_append]
  cases h : f x with
  | none => exact congrArg (xs.filterMap f ++ ·) (List.filterMap_cons_none h)
  | some _ => exact congrArg (xs.filterMap f ++ ·) (List.filterMap_cons_some h)
theorem state_snoc (ks : List (Clip F)) (v : Clip F) : state g above vs (ks ++ [v]) =
    vars g above vs (ks.map Clip.author ++ [v.author]) (ks.filterMap (Clip.code g.levels) ++ (v.code g.levels).toList) (ks.filterMap (Clip.vector g.threshold) ++ (v.vector g.threshold).toList)
      (mediaOf above ks ++ v.post.facts.media.toList) (hashesOf above ks ++ v.post.md5s) (ks ++ [v]) := by
  have h1 : (ks ++ [v]).map Clip.author = ks.map Clip.author ++ [v.author] := by simp
  have h2 : mediaOf above (ks ++ [v]) = mediaOf above ks ++ v.post.facts.media.toList := by
    unfold mediaOf
    rw [filterMap_snoc]
    exact (List.append_assoc _ _ _).symm
  have one : ([v] : List (Clip F)).flatMap (·.post.md5s) = v.post.md5s := by simp
  have h3 : hashesOf above (ks ++ [v]) = hashesOf above ks ++ v.post.md5s := by
    unfold hashesOf
    rw [List.flatMap_append, one]
    exact (List.append_assoc _ _ _).symm
  unfold state
  rw [h1, h2, h3, filterMap_snoc, filterMap_snoc]

/-- After five are kept nothing is added. -/
theorem full_stays (ks : List (Clip F)) (h : ks.length = most) (us : List (Clip F)) : us.foldl (addClip fm root g above) ks = ks := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have e : addClip fm root g above ks u = ks := by unfold addClip; exact ite_eq_left h
    rw [List.foldl_cons, e, ih]

theorem loop_run (us ks : List (Clip F)) : forLoop (turn (inTake fm root) (.var "video") turnTree) (us.map Clip.enc) (state g above vs ks) =
    .ok .unit (state g above vs (us.foldl (addClip fm root g above) ks)) := by
  induction us generalizing ks with
  | nil => rfl
  | cons u us ih =>
    have one : turn (inTake fm root) (.var "video") turnTree u.enc (state g above vs ks) = if ks.length = most then .brk (state g above vs ks)
        else if clash fm root g above ks u then .cont (state g above vs ks) else .ok .unit (state g above vs (ks ++ [u])) := by
      rw [state_snoc]
      exact turn_run fm root g above vs (ks.map Clip.author) (ks.filterMap (Clip.code g.levels)) (ks.filterMap (Clip.vector g.threshold)) (mediaOf above ks) (hashesOf above ks) ks u
    by_cases h0 : ks.length = most
    · rw [full_stays fm root g above ks h0]
      rw [ite_eq_left h0] at one
      simp only [List.map_cons, forLoop, one]
    · rw [ite_eq_right h0] at one
      cases h1 : clash fm root g above ks u with
      | true =>
        have e : addClip fm root g above ks u = ks := by unfold addClip; rw [ite_eq_right h0, h1]; rfl
        rw [ite_eq_left h1] at one
        rw [List.foldl_cons, e, ← ih ks]
        simp only [List.map_cons, forLoop, one]
      | false =>
        have e : addClip fm root g above ks u = ks ++ [u] := by unfold addClip; rw [ite_eq_right h0, h1]; rfl
        rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true)] at one
        rw [List.foldl_cons, e, ← ih (ks ++ [u])]
        simp only [List.map_cons, forLoop, one]

/-! ## The function -/

theorem joinLists_map {α β : Type} (e : β → Val F) (f : α → List β) (xs : List α) :
    LateSelectionProof.joinLists ((xs.map f).map fun l => (.list (l.map e) : Val F)) = some ((xs.flatMap f).map e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, LateSelectionProof.joinLists, ih, Option.map_some, List.flatMap_cons, List.map_append]

theorem ids_run (s : Env F) {l : Nat} (h : find "main_feed" s = some (l, encs above)) :
    eval (inTake fm root) aboveIds s = .ok (.list ((above.filterMap (·.facts.media)).map u64)) s :=
  collect_run (by kernel_rfl) (filterMap_run Late.enc u64 above (·.facts.media) (fun p => [("post", p.enc)]) (by kernel_rfl) (by kernel_rfl) (iter_run (by kernel_rfl) (var_run h))
    (fun _ => by kernel_rfl) fun p _ => field_run (u := p.enc) (var_run (l := s.length) (v := p.enc) (by kernel_rfl)) rfl p.has.media)

theorem hashes_run (s : Env F) {l : Nat} (h : find "main_feed" s = some (l, encs above)) (free : find "md5_hashes" s = none) :
    eval (inTake fm root) aboveHashes s = .ok (.list ((above.flatMap Late.md5s).map .str)) s := by
  refine collect_run (by kernel_rfl) (Eq.trans (meth_run (f := flatMapMeth) (by kernel_rfl) (iter_run (vs := above.map Late.enc) (by kernel_rfl) (var_run h))
    (args_fn (f := md5Fn fm) free (by kernel_rfl) (args_nil _)) (rd_list _ _ _)) ?_)
  show (mapF (fun vs s₀ => md5Fn fm (vs.map Arg.val) s₀) (above.map Late.enc) s).lazy.bind
    (fun us s => need ((LateSelectionProof.joinLists us).map Val.list) s "flat_map") = _
  rw [mapF_eq (fun vs s₀ => md5Fn fm (vs.map Arg.val) s₀) Late.enc Late.md5s (fun l => .list (l.map .str)) s above fun p _ => md5_run fm p s]
  show need ((LateSelectionProof.joinLists ((above.map Late.md5s).map fun l => (.list (l.map .str) : Val F))).map Val.list) s "flat_map" = _
  rw [joinLists_map]
  rfl

theorem take_body : eval (inTake fm root) takeBody (given g above vs) = .ok (.list ((distinct fm root g above vs).map Clip.enc)) (given g above vs) := by
  let s1 : Env F := ("authors", .set []) :: given g above vs
  let s2 : Env F := ("prefixes", .set []) :: s1
  let s3 : Env F := ("embeddings", .list []) :: s2
  let s4 : Env F := ("media_ids", .set ((above.filterMap (·.facts.media)).map u64)) :: s3
  let s5 : Env F := ("hashes", .set ((above.flatMap Late.md5s).map .str)) :: s4
  have first : ("kept", .list []) :: s5 = state g above vs [] := by
    have e1 : mediaOf above ([] : List (Clip F)) = above.filterMap (·.facts.media) := List.append_nil _
    have e2 : hashesOf above ([] : List (Clip F)) = above.flatMap Late.md5s := List.append_nil _
    unfold state
    rw [e1, e2]
    -- `have` marks the goal, and `kernel_rfl` reads only an unmarked one.
    refine Eq.trans ?_ rfl
    kernel_rfl
  have capacity : eval (inTake fm root) (.call (.var "Vec::with_capacity") (.cons (.path "VIDEO_CAROUSEL_MAX_VIDEOS") .nil)) s5 = .ok (.list []) s5 := by kernel_rfl
  have ids := ids_run fm root above s3 (l := 1) (by kernel_rfl)
  have hashes := hashes_run fm root above s4 (l := 1) (by kernel_rfl) (by kernel_rfl)
  have loop : stmts (inTake fm root) loopTree (state g above vs []) =
      .ok (.list ((distinct fm root g above vs).map Clip.enc)) (state g above vs (distinct fm root g above vs)) := by
    have run := for_run (G := inTake fm root) (p := .var "video") (it := .var "ranked") (b := turnTree) (v := .list (vs.map Clip.enc)) (vs := vs.map Clip.enc)
      (var_run (l := 0) (by kernel_rfl)) rfl (loop_run fm root g above vs vs [])
    have e : stmts (inTake fm root) loopTree (state g above vs []) =
        (eval (inTake fm root) (.forE (.var "video") (.var "ranked") turnTree) (state g above vs [])).bind fun _ s => stmts (inTake fm root) (.cons (.var "kept") .nil) s := by
      unfold loopTree
      first | rfl | (simp only [stmts]; done)
    rw [e, run, bind_ok, last_run (e := .var "kept") (by intro _ _ _ _ h; cases h)]
    exact var_run (l := 10) (by kernel_rfl)
  unfold takeBody
  rw [blk_run]
  refine Eq.trans (congrArg (Res.pop _) (?_ : _ = Res.ok (Val.list ((distinct fm root g above vs).map Clip.enc)) (state g above vs (distinct fm root g above vs)))) ?_
  · refine Eq.trans (let_mut (s := given g above vs) (v := .set []) (w := .set []) (by kernel_rfl) (by kernel_rfl)) ?_
    refine Eq.trans (let_mut (s := s1) (v := .set []) (w := .set []) (by kernel_rfl) (by kernel_rfl)) ?_
    refine Eq.trans (let_mut (s := s2) (v := .list []) (w := .list []) (by kernel_rfl) (by kernel_rfl)) ?_
    refine Eq.trans (let_mut (s := s3) (w := .set ((above.filterMap (·.facts.media)).map u64)) ids (by kernel_rfl)) ?_
    refine Eq.trans (let_mut (s := s4) (w := .set ((above.flatMap Late.md5s).map .str)) hashes (by kernel_rfl)) ?_
    refine Eq.trans (let_mut (s := s5) (w := .list []) capacity (by kernel_rfl)) ?_
    exact Eq.trans (congrArg (stmts (inTake fm root) loopTree) first) loop
  · have back : popTo (given g above vs).length (state g above vs (distinct fm root g above vs)) = given g above vs := by kernel_rfl
    exact congrArg (Res.ok (Val.list ((distinct fm root g above vs).map Clip.enc))) back

/-- **The parsed `take_distinct`.** -/
theorem take_run (s : Env F) : takeFn fm root [.val (.list (vs.map Clip.enc)), .val (encs above), .val (.bool g.byAuthor), .val (usz g.levels), .val (optV .flt g.threshold)] s =
    .ok (.list ((distinct fm root g above vs).map Clip.enc)) s := by
  unfold takeFn
  rw [take_shape]
  have body := take_body fm root g above vs
  refine Eq.trans (callFn_run (G := takeCtx fm root) (self := "Self") (s' := given g above vs) (v := .list ((distinct fm root g above vs).map Clip.enc))
    (e := [("ranked", .list (vs.map Clip.enc)), ("main_feed", encs above), ("dedupe_by_author", .bool g.byAuthor), ("semantic_id_dedupe_levels", usz g.levels),
      ("embedding_dedupe_threshold", optV .flt g.threshold)]) (by kernel_rfl) ?_ (.inl body) ?_) ?_
  · cases g.threshold <;> kernel_rfl
  · cases g.threshold <;> kernel_rfl
  · kernel_rfl
end
end
end CarouselSelectionProof
