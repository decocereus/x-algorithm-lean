import TopKProof.Context
import SelectorProof.Eval

/-! What each parsed function around `select` computes on encoded posts and requests. -/
namespace TopKProof
open Bridge SelectorProof
variable {F : Type}

/-! ## Library methods, stated here so that this file needs fewer modules -/

@[rust] theorem take_eq (fm : FloatModel F) (vs : List (Val F)) (n : Nat) (s : Env F) :
    M.take fm (.list vs) [.val (usz n)] s = .ok (.list (vs.take n)) s := by
  simp [M.take, usz]

@[rust] theorem min_eq (fm : FloatModel F) (a b : Nat) (s : Env F) :
    M.min fm (usz a) [.val (usz b)] s = .ok (usz (min a b)) s := by
  simp only [M.min, usz, unify, ite_true, Option.map_some, need]
  congr 2
  split <;> omega

@[rust] theorem splitOff_eq (fm : FloatModel F) (pl) (vs : List (Val F)) (n : Nat) (s : Env F) :
    MM.splitOff fm pl (.list vs) [.val (usz n)] s =
      if n ≤ vs.length then .ok (.list (vs.take n), .list (vs.drop n)) s else .panic := by
  simp [MM.splitOff, usz]

/-! ## Encoded data -/

@[rust] theorem isRef_post (c : Post F) : isRef c.enc = false := rfl
@[rust] theorem isRef_request (q : Request F) : isRef q.enc = false := rfl
@[rust] theorem fieldV_post (f : String) (c : Post F) : fieldV f c.enc = assoc f c.fields := rfl
@[rust] theorem fieldV_request (f : String) (q : Request F) : fieldV f q.enc = assoc f q.fields := rfl
@[rust] theorem rd_post (fm : FloatModel F) (s : Env F) (c : Post F) : rd fm s c.enc = .some c.enc := rfl
@[rust] theorem rd_request (fm : FloatModel F) (s : Env F) (q : Request F) : rd fm s q.enc = .some q.enc := rfl
@[rust] theorem coerce_post (t : Rs) (c : Post F) : coerce t c.enc = c.enc := by
  induction t <;> simp_all [coerce, Post.enc]
@[rust] theorem coerce_request (t : Rs) (q : Request F) : coerce t q.enc = q.enc := by
  induction t <;> simp_all [coerce, Request.enc]

attribute [rust] plain withSid enums ctorV boolV i32V popular moe Source.enc Post.fields Request.fields

/-! ## Request switches -/

@[rust] theorem sid_eq (fm : FloatModel F) (q : Request F) (s : Env F) :
    sidFn fm [.val q.enc] s = .ok (.bool q.enable_sid_source) s := by
  simp [sidFn, Src.sidSourceEnabled, rust]

@[rust] theorem moe_eq (fm : FloatModel F) (q : Request F) (s : Env F) :
    moeFn fm [.val q.enc] s = .ok (.bool q.moeCarouselOnly) s := by
  cases h1 : q.enable_video_carousel_moe_source <;> cases h2 : q.enable_phoenix_moe_source <;>
    simp [moeFn, Src.moeSourceIsCarouselOnly, rust, h1, h2, Request.moeCarouselOnly]

@[rust] theorem wanted_eq (fm : FloatModel F) (q : Request F) (s : Env F) :
    isWantedFn fm [.val q.enc] s = .ok (.bool (q.request_type == "RequestType::ForYou" &&
      q.enable_video_carousel && !q.video_carousel_hidden && !q.is_bottom_request)) s := by
  by_cases h : q.request_type = "RequestType::ForYou" <;> cases h1 : q.enable_video_carousel <;>
    cases h2 : q.video_carousel_hidden <;> simp [isWantedFn, Src.isWanted, rust, h, h1, h2]

@[rust] theorem enabled_eq (fm : FloatModel F) (q : Request F) (s : Env F) :
    isEnabledFn fm [.val q.enc] s = .ok (.bool q.carousel) s := by
  generalize h1 : (q.request_type == "RequestType::ForYou" && q.enable_video_carousel &&
    !q.video_carousel_hidden && !q.is_bottom_request) = b
  cases b <;> simp [isEnabledFn, Src.isEnabled, rust, h1, Request.carousel]

/-! ## Retrieval sources -/

@[rust] theorem carouselOnly_eq (fm : FloatModel F) (m : Bool) (c : Post F) (s : Env F) :
    isCarouselOnlyFn fm [.val c.enc, .val (.bool m)] s =
      .ok (.bool (c.carousel_only || (!c.retrieval_sources.isEmpty && c.retrieval_sources.all fun s =>
        s.served == popular || s.served == moe && m))) s := by
  cases h1 : c.carousel_only
  · cases h2 : c.retrieval_sources.isEmpty
    · simp [isCarouselOnlyFn, Src.isCarouselOnly, unitMatch, rewrite, unitArms, isRead, rust, h1, h2]
      rw [allF_eq _ Source.enc (fun s => s.served == popular || s.served == moe && m)]
      · simp [rust]
      · intro x _
        by_cases h : x.served = popular <;> by_cases h' : x.served = moe <;> simp_all [rust]
    · simp [isCarouselOnlyFn, Src.isCarouselOnly, unitMatch, rewrite, unitArms, isRead, rust, h1, h2]
  · simp [isCarouselOnlyFn, Src.isCarouselOnly, unitMatch, rewrite, unitArms, isRead, rust, h1]

@[rust] theorem open_eq (fm : FloatModel F) (c : Post F) (s : Env F) :
    openFn fm [.val c.enc] s = .ok (.flt (openScore fm c)) s := by
  cases h : c.video_open_score <;> simp [openFn, Src.videoOpenScore, rust, openScore, h]

@[rust] theorem original_post (fm : FloatModel F) (c : Post F) (s : Env F) :
    originalIdFn fm [.val c.enc] s = .ok (u64 (c.retweeted_tweet_id.getD c.tweet_id)) s := by
  cases h : c.retweeted_tweet_id <;> simp [originalIdFn, Bridge.Src.getOriginalTweetId, rust, h]

theorem containsV_u64 (fm : FloatModel F) (xs : List Nat) (n : Nat) :
    containsV fm (xs.map u64) (u64 n) = xs.contains n :=
  contains_map fm u64 (eqTrue_u64 fm) xs n

theorem keysOk_u64 (fm : FloatModel F) (xs : List Nat) (n : Nat) :
    keysOk fm (xs.map u64) (u64 n) = true :=
  keysOk_map fm u64 (fun a b => by simp [valEq_u64]) xs n

@[rust] theorem seen_eq (fm : FloatModel F) (q : Request F) (c : Post F) (s : Env F) :
    wasSeenFn fm [.val (.set (q.seen_carousel_video_ids.map u64)), .val c.enc] s =
      .ok (.bool (seen q c)) s := by
  cases h : q.seen_carousel_video_ids.contains c.tweet_id <;>
    simp [wasSeenFn, Src.wasSeen, rust, containsV_u64, keysOk_u64, seen]

@[rust] theorem video_eq (fm : FloatModel F) (c : Post F) (s : Env F) :
    isVideoFn fm [.val c.enc] s = .ok (.bool (carouselVideo c)) s := by
  cases h1 : c.has_video with
  | none => simp [isVideoFn, Src.isCarouselVideo, rust, h1, carouselVideo]
  | some b => cases b <;> cases h2 : c.media_count <;> cases h3 : c.in_reply_to_tweet_id <;>
      simp [isVideoFn, Src.isCarouselVideo, rust, h1, h2, h3, carouselVideo]

/-! ## Ranking -/

theorem coerce_ordering (o : Ordering) : coerce (.ty "Ordering" .nil) (ordV o : Val F) = ordV o := by
  cases o <;> rfl

theorem coerce_self (v : Val F) : coerce (.ty "Self" .nil) v = v := by
  cases v with
  | int t n => cases t <;> rfl
  | _ => rfl
theorem coerce_scoring (v : Val F) : coerce (.ty "CarouselScoring" .nil) v = v := by
  cases v with
  | int t n => cases t <;> rfl
  | _ => rfl

@[rust] theorem rank_eq {W : World F} {q : Request F} {score : Post F → F} (h : Scores W q score)
    (a b : Post F) (s : Env F) :
    W.rank [.val (W.scoring q.enc), .val a.enc, .val b.enc] s =
      .ok (ordV (rankOrd W.sel.fm score a b)) s := by
  have h1 := fun s => rd_of (fm := W.sel.fm) (s := s) h.value
  have h2 := h.score
  generalize W.scoring q.enc = v at *
  have h3 := coerce_self v
  cases e : W.sel.fm.total (score b) (score a) <;>
    simp [World.rank, Src.rank, rust, h1, h2, h3, thenWithMeth, rankOrd, e, coerce_ordering]

theorem rankOrd_swap {fm : FloatModel F} (T : TotalLaws fm) (score : Post F → F) (a b : Post F) :
    rankOrd fm score b a = (rankOrd fm score a b).swap := by
  simp only [rankOrd]
  rw [T.swap (score b) (score a), T.swap (openScore fm b) (openScore fm a)]
  cases fm.total (score b) (score a) <;> simp

theorem eq_of_both {fm : FloatModel F} (T : TotalLaws fm) {x y : F}
    (h1 : (fm.total x y != .gt) = true) (h2 : (fm.total y x != .gt) = true) : fm.total x y = .eq := by
  rw [T.swap x y] at h2
  cases h : fm.total x y <;> simp_all

theorem rankOrd_trans {fm : FloatModel F} (T : TotalLaws fm) (score : Post F → F) (a b c : Post F)
    (h1 : (rankOrd fm score a b != .gt) = true) (h2 : (rankOrd fm score b c != .gt) = true) :
    (rankOrd fm score a c != .gt) = true := by
  have key : ∀ x y : Post F, (rankOrd fm score x y != .gt) = true →
      (fm.total (score y) (score x) != .gt) = true := by
    intro x y h
    simp only [rankOrd] at h
    split at h
    · rename_i e; rw [e]; rfl
    · exact h
  have k1 := key _ _ h1
  have k2 := key _ _ h2
  have k := T.trans _ _ _ k2 k1
  have up : ∀ x y : Post F, fm.total (score y) (score x) = .eq → (fm.total (score x) (score y) != .gt) = true := by
    intro x y h; rw [T.swap (score y) (score x), h]; rfl
  by_cases e : fm.total (score c) (score a) = .eq
  · -- all three carousel scores are then equal
    have e1 : fm.total (score b) (score a) = .eq :=
      eq_of_both T k1 (T.trans _ _ _ (up _ _ e) k2)
    have e2 : fm.total (score c) (score b) = .eq :=
      eq_of_both T k2 (T.trans _ _ _ k1 (up _ _ e))
    simp only [rankOrd, e, e1, e2, ite_true] at *
    exact T.trans _ _ _ h2 h1
  · simp only [rankOrd, e, ite_false]; exact k

/-- Changing fields that `rest` does not hold leaves `rest` alone. -/
theorem overlay_rest (fs rest : List (String × Val F)) (h : ∀ p ∈ rest, assoc p.1 fs = .none) :
    overlay fs rest = rest := by
  induction rest with
  | nil => rfl
  | cons p r ih =>
    simp only [overlay, h p (by simp), ih fun q hq => h q (by simp [hq]), Option.getD_none]

theorem mark_enc (c : Post F) :
    Val.struct "PostCandidate" (overlay [("video_carousel_extra", .bool true)] c.fields) = c.mark.enc := by
  have h := overlay_rest [("video_carousel_extra", .bool true)] c.rest fun p hp => by
    simp [assoc, (c.rest_ok p hp).2.2.symm]
  simp [Post.enc, Post.fields, Post.mark, h, overlay, assoc]

theorem clear_enc (c : Post F) :
    Val.struct "PostCandidate" (overlay [("score", .none), ("carousel_only", .bool true)] c.fields) =
      c.clear.enc := by
  have h := overlay_rest [("score", .none), ("carousel_only", .bool true)] c.rest fun p hp => by
    simp [assoc, (c.rest_ok p hp).1.symm, (c.rest_ok p hp).2.1.symm]
  simp [Post.enc, Post.fields, Post.clear, h, overlay, assoc]

/-- The parsed `top_videos_by_carousel_score`: videos not seen before, best first, `n` at most, marked. -/
@[rust] theorem top_eq {W : World F} {q : Request F} {score : Post F → F} (h : Scores W q score)
    (T : TotalLaws W.sel.fm) (hS : StableSort W.sel.stable) (cs : List (Post F)) (n : Nat) (s : Env F) :
    W.top [.val (.list (cs.map Post.enc)), .val (usz n), .val (W.scoring q.enc),
        .val (.set (q.seen_carousel_video_ids.map u64))] s =
      .ok (.list (((((cs.filter fun c => carouselVideo c && !seen q c).mergeSort fun a b =>
        rankOrd W.sel.fm score a b != .gt).take n).map Post.mark).map Post.enc)) s := by
  have h1 := fun s => rd_of (fm := W.sel.fm) (s := s) h.value
  have h2 := coerce_scoring (W.scoring q.enc)
  simp [World.top, Src.topVideos, rust, h1, h2, -List.map_map, -List.map_take]
  rw [splitF_eq _ Post.enc (fun c => carouselVideo c && !seen q c)]
  · simp [rust, -List.map_map, -List.map_take]
    rw [sortMeth_run _ _ _ Post.enc (rankOrd W.sel.fm score) (cs.filter fun c => carouselVideo c && !seen q c)]
    · rw [hS.sorts _ _ (totalOn_map Post.enc _ (rankOrd W.sel.fm score) ?_ (rankOrd_swap T score)
        (rankOrd_trans T score) _), map_mergeSort_of Post.enc _ (rankOrd W.sel.fm score)]
      · simp [rust, -List.map_map, -List.map_take]
        rw [← List.map_take, mapF_eq _ Post.enc Post.mark Post.enc]
        · simp [rust, -List.map_map, -List.map_take]
        · intro c _
          have e := mark_enc c
          simp only [Post.enc] at e ⊢
          simp only [Val.struct.injEq, true_and] at e
          simp [rust]
          exact e
      · intro a b; simp [cmpOf, rust, h1, rank_eq h]
      · intro a b; simp [cmpOf, rust, h1, rank_eq h]
    · intro a b; simp [cmpOf, rust, h1, rank_eq h]
    · simp [rust]
  · intro c _
    cases e : carouselVideo c <;> simp [rust, e]

/-! ## The closure of `allowed_source` -/

/-- What `allowed_source(query)` returns: the values of its two variables and its argument. -/
def allowedV (q : Request F) : Val F := .closure [("code", .str allowedName), ("captured", .closure
  [("popular_only", .bool q.enable_video_carousel_popular_only),
   ("moe_only", .bool (q.enable_video_carousel_moe_only && !q.enable_sid_source)), ("query", q.enc)])]

@[rust] theorem allowed_eq (fm : FloatModel F) (q : Request F) (s : Env F) :
    allowedFn fm [.val q.enc] s = .ok (allowedV q) s := by
  cases h : q.enable_video_carousel_moe_only <;>
    simp [allowedFn, makeClosure, Src.allowedSource, unitMatch, rewrite, endsInClosure, rust, allowedV, h]

@[rust] theorem allowedCall_eq (fm : FloatModel F) (q : Request F) (c : Post F) (s : Env F) (l : Nat)
    (h : Bridge.find "allowed_source" s = .some (l, allowedV q)) :
    allowedCall fm [.val c.enc] s = .ok (.bool (allowed q c)) s := by
  unfold allowed
  generalize hm : (q.enable_video_carousel_moe_only && !q.enable_sid_source) = m at *
  simp only [allowedV, hm] at h
  generalize hp : q.enable_video_carousel_popular_only = p at *
  cases hb : m || p with
  | false =>
    simp at hb
    simp [allowedCall, callClosure, Src.allowedSource, unitMatch, rewrite, unitArms, isRead, endsInClosure, h,
      rust, hb.1, hb.2]
  | true =>
    simp [allowedCall, callClosure, Src.allowedSource, unitMatch, rewrite, unitArms, isRead, endsInClosure, h, rust]
    rw [anyF_eq _ Source.enc (fun s => s.served == moe && m || s.served == popular && p)]
    · simp [rust]
    · intro x _
      by_cases h : x.served = popular <;> by_cases h' : x.served = moe <;> simp_all [rust]

end TopKProof
