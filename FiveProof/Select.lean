import FiveProof.Stage

/-!
The parsed `TopKScoreSelector::select` and `Selector::run`, on any type of post and on any request with the fields that they read. The proofs are
those of `TopKProof/Leaves.lean` and `TopKProof/Select.lean`, with `Lens` for the posts and `Wants` for the request.
-/
namespace FiveProof
open Bridge SelectorProof TopKProof
open PageProof (queryV Clean scores)
variable {F C : Type}
set_option linter.unusedSimpArgs false

/-- The request with the fields `fs` and the feature table `ps` has what `q` says. -/
structure Wants (fs ps : List (String × Val F)) (q : Request F) : Prop where
  kind : assoc "request_type" fs = .some (ctorV q.request_type)
  eligible : assoc "video_carousel_eligible" fs = .some (.bool q.video_carousel_eligible)
  hidden : assoc "video_carousel_hidden" fs = .some (.bool q.video_carousel_hidden)
  bottom : assoc "is_bottom_request" fs = .some (.bool q.is_bottom_request)
  seen : assoc "seen_carousel_video_ids" fs = .some (.set (q.seen_carousel_video_ids.map u64))
  params : assoc "params" fs = .some (.struct "Params" ps)
  carousel : assoc "EnableVideoCarousel" ps = .some (.bool q.enable_video_carousel)
  moeSource : assoc "EnableVideoCarouselMoeSource" ps = .some (.bool q.enable_video_carousel_moe_source)
  phoenixMoe : assoc "EnablePhoenixMOESource" ps = .some (.bool q.enable_phoenix_moe_source)
  sid : assoc "EnableSidSource" ps = .some (.bool q.enable_sid_source)
  moeOnly : assoc "EnableVideoCarouselMoeOnly" ps = .some (.bool q.enable_video_carousel_moe_only)
  popularOnly : assoc "EnableVideoCarouselPopularOnly" ps = .some (.bool q.enable_video_carousel_popular_only)
  extra : assoc "VideoCarouselExtraCandidates" ps = .some (usz q.video_carousel_extra_candidates)

@[rust] theorem isRef_query (fs : List (String × Val F)) : isRef (queryV fs) = false := rfl
@[rust] theorem fieldV_query (f : String) (fs : List (String × Val F)) : fieldV f (queryV fs) = assoc f fs := rfl
@[rust] theorem rd_query (fm : FloatModel F) (s : Env F) (fs : List (String × Val F)) : rd fm s (queryV fs) = .some (queryV fs) := rfl
@[rust] theorem coerce_query (t : Rs) (fs : List (String × Val F)) : coerce t (queryV fs) = queryV fs := by
  induction t <;> simp_all [coerce, queryV]

section
variable {fs ps : List (String × Val F)} {q : Request F} (w : Wants fs ps q) (V : Lens F C)
include w

theorem sid_on (fm : FloatModel F) (s : Env F) : sidFn fm [.val (queryV fs)] s = .ok (.bool q.enable_sid_source) s := by
  simp [sidFn, Src.sidSourceEnabled, rust, w.params, w.sid]

theorem moe_on (fm : FloatModel F) (s : Env F) : moeFn fm [.val (queryV fs)] s = .ok (.bool q.moeCarouselOnly) s := by
  cases h1 : q.enable_video_carousel_moe_source <;> cases h2 : q.enable_phoenix_moe_source <;>
    simp [moeFn, Src.moeSourceIsCarouselOnly, rust, sid_on w, w.params, w.moeSource, w.phoenixMoe, h1, h2, Request.moeCarouselOnly]

theorem wanted_on (fm : FloatModel F) (s : Env F) :
    isWantedFn fm [.val (queryV fs)] s = .ok (.bool (q.request_type == "RequestType::ForYou" &&
      q.enable_video_carousel && !q.video_carousel_hidden && !q.is_bottom_request)) s := by
  by_cases h : q.request_type = "RequestType::ForYou" <;> cases h1 : q.enable_video_carousel <;>
    cases h2 : q.video_carousel_hidden <;> simp [isWantedFn, Src.isWanted, rust, w.params, w.kind, w.carousel, w.hidden, w.bottom, h, h1, h2]

theorem enabled_on (fm : FloatModel F) (s : Env F) : isEnabledFn fm [.val (queryV fs)] s = .ok (.bool q.carousel) s := by
  generalize h1 : (q.request_type == "RequestType::ForYou" && q.enable_video_carousel &&
    !q.video_carousel_hidden && !q.is_bottom_request) = b
  cases b <;> simp [isEnabledFn, Src.isEnabled, rust, wanted_on w, w.eligible, h1, Request.carousel]

omit w in
theorem only_on (fm : FloatModel F) (m : Bool) (c : C) (s : Env F) :
    isCarouselOnlyFn fm [.val (V.enc c), .val (.bool m)] s =
      .ok (.bool ((V.post c).carousel_only || (!(V.post c).retrieval_sources.isEmpty && (V.post c).retrieval_sources.all fun s =>
        s.served == popular || s.served == moe && m))) s := by
  show _ = Res.ok (Val.bool ((V.view c).post.carousel_only || (!(V.view c).post.retrieval_sources.isEmpty && (V.view c).post.retrieval_sources.all _))) s
  cases h1 : (V.view c).post.carousel_only
  · cases h2 : (V.view c).post.retrieval_sources.isEmpty
    · simp [isCarouselOnlyFn, Src.isCarouselOnly, unitMatch, rewrite, unitArms, isRead, rust, h1, h2]
      rw [allF_eq _ Source.enc (fun s => s.served == popular || s.served == moe && m)]
      · simp [rust]
      · intro x _
        by_cases h : x.served = popular <;> by_cases h' : x.served = moe <;> simp_all [rust]
    · simp [isCarouselOnlyFn, Src.isCarouselOnly, unitMatch, rewrite, unitArms, isRead, rust, h1, h2]
  · simp [isCarouselOnlyFn, Src.isCarouselOnly, unitMatch, rewrite, unitArms, isRead, rust, h1]

omit w in
theorem open_on (fm : FloatModel F) (c : C) (s : Env F) : openFn fm [.val (V.enc c)] s = .ok (.flt (openScore fm (V.post c))) s := by
  show _ = Res.ok (Val.flt ((V.view c).post.video_open_score.getD _)) s
  cases h : (V.view c).post.video_open_score <;> simp [openFn, Src.videoOpenScore, rust, h]

omit w in
theorem original_on (fm : FloatModel F) (c : C) (s : Env F) :
    originalIdFn fm [.val (V.enc c)] s = .ok (u64 ((V.post c).retweeted_tweet_id.getD (V.post c).tweet_id)) s := by
  show _ = Res.ok (u64 ((V.view c).post.retweeted_tweet_id.getD (V.view c).post.tweet_id)) s
  cases h : (V.view c).post.retweeted_tweet_id <;> simp [originalIdFn, Bridge.Src.getOriginalTweetId, rust, h]

omit w in
theorem seen_on (fm : FloatModel F) (c : C) (s : Env F) :
    wasSeenFn fm [.val (.set (q.seen_carousel_video_ids.map u64)), .val (V.enc c)] s = .ok (.bool (TopKProof.seen q (V.post c))) s := by
  show _ = Res.ok (Val.bool (q.seen_carousel_video_ids.contains (V.view c).post.tweet_id || q.seen_carousel_video_ids.contains (V.post c |>.retweeted_tweet_id.getD (V.post c).tweet_id))) s
  cases h : q.seen_carousel_video_ids.contains (V.view c).post.tweet_id <;>
    simp [wasSeenFn, Src.wasSeen, rust, original_on V, TopKProof.containsV_u64, TopKProof.keysOk_u64, h] <;> simp_all

omit w in
theorem video_on (fm : FloatModel F) (c : C) (s : Env F) : isVideoFn fm [.val (V.enc c)] s = .ok (.bool (carouselVideo (V.post c))) s := by
  show _ = Res.ok (Val.bool ((V.view c).post.has_video == some true && (V.view c).post.media_count.all (· ≤ 1) && (V.view c).post.in_reply_to_tweet_id.isNone &&
    (V.view c).post.video_open_score.isSome)) s
  cases h1 : (V.view c).post.has_video with
  | none => simp [isVideoFn, Src.isCarouselVideo, rust, h1]
  | some b => cases b <;> cases h2 : (V.view c).post.media_count <;> cases h3 : (V.view c).post.in_reply_to_tweet_id <;>
      simp [isVideoFn, Src.isCarouselVideo, rust, h1, h2, h3]

/-! ## Ranking for the carousel -/

/-- `CarouselScoring::from_query` returns a value, and `CarouselScoring::score` one number for each post, with no side effect. Both are parameters. -/
structure Carousel (V : Lens F C) (T : World F) (fs : List (String × Val F)) (score : C → F) : Prop where
  value : isRef (T.scoring (queryV fs)) = false
  score : ∀ c s, T.carouselScore [.val (T.scoring (queryV fs)), .val (V.enc c)] s = .ok (.flt (score c)) s

/-- Higher carousel score first, then higher `video_open_score`. -/
def openOrd (V : Lens F C) (fm : FloatModel F) (score : C → F) (a b : C) : Ordering :=
  if fm.total (score b) (score a) = .eq then fm.total (openScore fm (V.post b)) (openScore fm (V.post a)) else fm.total (score b) (score a)

omit w in
theorem rank_on {T : World F} {score : C → F} (h : Carousel V T fs score) (a b : C) (s : Env F) :
    T.rank [.val (T.scoring (queryV fs)), .val (V.enc a), .val (V.enc b)] s = .ok (ordV (openOrd V T.sel.fm score a b)) s := by
  have h1 := fun s => rd_of (fm := T.sel.fm) (s := s) h.value
  have h2 := h.score
  generalize T.scoring (queryV fs) = v at *
  have h3 := coerce_self v
  cases e : T.sel.fm.total (score b) (score a) <;>
    simp [World.rank, Src.rank, rust, open_on V, h1, h2, h3, thenWithMeth, openOrd, e, coerce_ordering]

omit w in
theorem openOrd_swap {fm : FloatModel F} (T : TotalLaws fm) (score : C → F) (a b : C) : openOrd V fm score b a = (openOrd V fm score a b).swap := by
  simp only [openOrd]
  rw [T.swap (score b) (score a), T.swap (openScore fm (V.post b)) (openScore fm (V.post a))]
  cases fm.total (score b) (score a) <;> simp

omit w in
theorem openOrd_trans {fm : FloatModel F} (T : TotalLaws fm) (score : C → F) (a b c : C)
    (h1 : (openOrd V fm score a b != .gt) = true) (h2 : (openOrd V fm score b c != .gt) = true) : (openOrd V fm score a c != .gt) = true := by
  have key : ∀ x y : C, (openOrd V fm score x y != .gt) = true → (fm.total (score y) (score x) != .gt) = true := by
    intro x y h
    simp only [openOrd] at h
    split at h
    · rename_i e; rw [e]; rfl
    · exact h
  have k1 := key _ _ h1
  have k2 := key _ _ h2
  have up : ∀ x y : C, fm.total (score y) (score x) = .eq → (fm.total (score x) (score y) != .gt) = true := by
    intro x y h; rw [T.swap (score y) (score x), h]; rfl
  by_cases e : fm.total (score c) (score a) = .eq
  · have e1 : fm.total (score b) (score a) = .eq := eq_of_both T k1 (T.trans _ _ _ (up _ _ e) k2)
    have e2 : fm.total (score c) (score b) = .eq := eq_of_both T k2 (T.trans _ _ _ k1 (up _ _ e))
    simp only [openOrd, e, e1, e2, ite_true] at *
    exact T.trans _ _ _ h2 h1
  · simp only [openOrd, e, ite_false]; exact T.trans _ _ _ k2 k1

omit w in
/-- The parsed `top_videos_by_carousel_score`. -/
theorem top_on {T : World F} {score : C → F} (h : Carousel V T fs score) (L : TotalLaws T.sel.fm) (hS : StableSort T.sel.stable) (cs : List C) (n : Nat) (s : Env F) :
    T.top [.val (.list (cs.map V.enc)), .val (usz n), .val (T.scoring (queryV fs)), .val (.set (q.seen_carousel_video_ids.map u64))] s =
      .ok (.list (((((cs.filter fun c => carouselVideo (V.post c) && !TopKProof.seen q (V.post c)).mergeSort fun a b =>
        openOrd V T.sel.fm score a b != .gt).take n).map V.mark).map V.enc)) s := by
  have h1 := fun s => rd_of (fm := T.sel.fm) (s := s) h.value
  have h2 := coerce_scoring (T.scoring (queryV fs))
  simp [World.top, Src.topVideos, rust, h1, h2, -List.map_map, -List.map_take]
  rw [splitF_eq _ V.enc (fun c => carouselVideo (V.post c) && !TopKProof.seen q (V.post c))]
  · simp [rust, -List.map_map, -List.map_take]
    rw [sortMeth_run _ _ _ V.enc (openOrd V T.sel.fm score) (cs.filter fun c => carouselVideo (V.post c) && !TopKProof.seen q (V.post c))]
    · rw [hS.sorts _ _ (totalOn_map V.enc _ (openOrd V T.sel.fm score) ?_ (openOrd_swap V L score)
        (openOrd_trans V L score) _), map_mergeSort_of V.enc _ (openOrd V T.sel.fm score)]
      · simp [rust, -List.map_map, -List.map_take]
        rw [← List.map_take, mapF_eq _ V.enc V.mark V.enc]
        · simp [rust, -List.map_map, -List.map_take]
        · intro c _
          have e := V.mark_ c
          simp only [Lens.enc]
          simp [rust]
          exact e
      · intro a b; simp [cmpOf, rust, h1, rank_on V h]
      · intro a b; simp [cmpOf, rust, h1, rank_on V h]
    · intro a b; simp [cmpOf, rust, h1, rank_on V h]
    · simp [rust]
  · intro c _
    cases e : carouselVideo (V.post c) <;> simp [rust, video_on V, seen_on V, e]

/-! ## `allowed_source` -/

omit w in
/-- What `allowed_source(query)` returns. -/
def allowedV (q : Request F) (fs : List (String × Val F)) : Val F := .closure [("code", .str allowedName), ("captured", .closure
  [("popular_only", .bool q.enable_video_carousel_popular_only),
   ("moe_only", .bool (q.enable_video_carousel_moe_only && !q.enable_sid_source)), ("query", queryV fs)])]

theorem allowed_on (fm : FloatModel F) (s : Env F) : allowedFn fm [.val (queryV fs)] s = .ok (allowedV q fs) s := by
  cases h : q.enable_video_carousel_moe_only <;>
    simp [allowedFn, makeClosure, Src.allowedSource, unitMatch, rewrite, endsInClosure, rust, sid_on w, w.params, w.moeOnly, w.popularOnly, allowedV, h]

omit w in
theorem allowed_call (fm : FloatModel F) (c : C) (s : Env F) (l : Nat) (h : Bridge.find "allowed_source" s = .some (l, allowedV q fs)) :
    allowedCall fm [.val (V.enc c)] s = .ok (.bool (allowed q (V.post c))) s := by
  unfold allowed
  rw [show (V.post c).retrieval_sources = (V.view c).post.retrieval_sources from rfl]
  generalize hm : (q.enable_video_carousel_moe_only && !q.enable_sid_source) = m at *
  simp only [allowedV, hm] at h
  generalize hp : q.enable_video_carousel_popular_only = p at *
  cases hb : m || p with
  | false =>
    simp at hb
    simp [allowedCall, callClosure, Src.allowedSource, unitMatch, rewrite, unitArms, isRead, endsInClosure, h, rust, hb.1, hb.2]
  | true =>
    simp [allowedCall, callClosure, Src.allowedSource, unitMatch, rewrite, unitArms, isRead, endsInClosure, h, rust]
    rw [anyF_eq _ Source.enc (fun s => s.served == moe && m || s.served == popular && p)]
    · simp [rust]
    · intro x _
      by_cases h : x.served = popular <;> by_cases h' : x.served = moe <;> simp_all [rust]
end

/-! ## `select` -/

section
variable (V : Lens F C) (q : Request F)
/-- The posts that compete for the 50 places. -/
def rivals (cs : List C) : List C := cs.filter (fun c => !carouselOnly q (V.post c))
/-- `non_selected`: the rivals after the first 50, then the posts for the carousel only, cleared. -/
def rest (order cs : List C) : List C := order.drop limit ++ (cs.filter (fun c => carouselOnly q (V.post c))).map V.clear
/-- The copies for the video carousel. -/
def copies (fm : FloatModel F) (score : C → F) (left : List C) : List C :=
  if q.carousel then (((left.filter (fun c => eligible q (V.post c))).mergeSort fun a b => openOrd V fm score a b != .gt).take q.video_carousel_extra_candidates).map V.mark
  else []
/-- `selected` and `non_selected`, for rivals in the given order. -/
def chosen (fm : FloatModel F) (score : C → F) (order cs : List C) : List C × List C :=
  (order.take limit ++ copies V q fm score (rest V q order cs), rest V q order cs)
/-- A `SelectResult`. -/
def resultOf (r : List C × List C) : Val F := TopKProof.resultV (r.1.map V.enc) (r.2.map V.enc)
end

theorem select_sorted (V : Lens F C) {fs ps : List (String × Val F)} {q : Request F} (w : Wants fs ps q) {T : World F} {score : C → F} (h : Carousel V T fs score)
    (L : TotalLaws T.sel.fm) (hS : StableSort T.sel.stable) (cs order : List C) (s : Env F)
    (hs : ∀ s, T.sel.sort [.val me, .val (.list ((rivals V q cs).map V.enc))] s = .ok (.list (order.map V.enc)) s) :
    T.select [.val me, .val (queryV fs), .val (.list (cs.map V.enc))] s = .ok (resultOf V (chosen V q T.sel.fm score order cs)) s := by
  simp only [me, rivals] at hs
  simp [World.select, Src.select, rust, moe_on w, me, limitConst_eq, limit, allowedName, -List.map_map, -List.map_take]
  rw [splitF_eq _ V.enc (fun c => carouselOnly q (V.post c))]
  · simp [rust, hs, Nat.min_le_right, -List.map_map, -List.map_take]
    rw [mapF_eq _ V.enc V.clear V.enc]
    · have h1 : (order.map V.enc).take (min 50 order.length) = (order.take limit).map V.enc := by
        rw [← List.map_take, limit, ← List.take_take, List.take_length]
      have h2 : (order.map V.enc).drop (min 50 order.length) ++
          ((cs.filter (fun c => carouselOnly q (V.post c))).map V.clear).map V.enc = (rest V q order cs).map V.enc := by
        rw [← List.map_drop, ← List.map_append, rest, limit]
        congr 2
        by_cases h : 50 ≤ order.length
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]
      cases hq : q.carousel with
      | false =>
        simp [rust, enabled_on w, hq, h1, h2, resultOf, TopKProof.resultV, chosen, copies, -List.map_map, -List.map_take]
      | true =>
        simp [rust, enabled_on w, allowed_on w, hq, h1, h2, -List.map_map, -List.map_take]
        rw [splitF_eq _ V.enc (fun c => allowed q (V.post c))]
        · simp [rust, w.params, w.extra, w.seen, top_on V h L hS, fromQueryFn, -List.map_map, -List.map_take]
          have e : (rest V q order cs).filter (fun a => carouselVideo (V.post a) && !TopKProof.seen q (V.post a) && allowed q (V.post a)) =
              (rest V q order cs).filter (fun c => eligible q (V.post c)) :=
            List.filter_congr fun c _ => by simp [eligible, Bool.and_comm]
          rw [e, ← List.map_append]
          simp only [resultOf, TopKProof.resultV, chosen, copies, hq, ite_true]
        · intro c _
          simp [rust]
          rw [allowed_call (q := q) (fs := fs) V _ c _ _ rfl]
          simp [rust]
    · intro c _
      have e := V.clear_ c
      simp only [Lens.enc]
      simp [rust]
      exact e
  · intro c _
    simp [rust, only_on V, carouselOnly]

/-- If `sort` panics, so does `select`. -/
theorem select_panic (V : Lens F C) {fs ps : List (String × Val F)} {q : Request F} (w : Wants fs ps q) {T : World F} (cs : List C) (s : Env F)
    (hs : ∀ s, T.sel.sort [.val me, .val (.list ((rivals V q cs).map V.enc))] s = .panic) :
    T.select [.val me, .val (queryV fs), .val (.list (cs.map V.enc))] s = .panic := by
  simp only [me, rivals] at hs
  simp [World.select, Src.select, rust, moe_on w, me, limitConst_eq, limit, allowedName, -List.map_map, -List.map_take]
  rw [splitF_eq _ V.enc (fun c => carouselOnly q (V.post c))]
  · simp [rust, hs, -List.map_map, -List.map_take]
  · intro c _
    simp [rust, only_on V, carouselOnly]
end FiveProof
