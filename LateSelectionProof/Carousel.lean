import LateSelectionProof.Filters

/-!
The parsed `VideoCarouselFilter`: when it runs, what it keeps, what it removes, what it hands to `select_videos` and what it writes to the request.
-/
namespace LateSelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open TopKProof (Request popular moe allowed seen allowedName)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-! ## What it should do -/

/-- The post in the terms of `TopKProof`, for the two tests that `select` has too. -/
def Late.post (p : Late F) : TopKProof.Post F :=
  { tweet_id := p.facts.tweet_id, retweeted_tweet_id := p.facts.retweeted_tweet_id, retrieval_sources := p.facts.sources }

/-- The `match` on the brand safety verdict. A post without a verdict counts as risky. -/
def Late.safe (k : Tuning F) (p : Late F) : Bool := match p.facts.verdict with
  | some v => if v = highRisk then !k.highRisk else if v = mediumRisk then !k.mediumRisk else true
  | none => !k.highRisk && !k.mediumRisk
def Late.unlabelled (ex : List Int) (p : Late F) : Bool := !p.facts.labels.any fun l => ex.contains l.kind

/-- Where the pool for the carousel starts in the feed: after the 35 posts of the result, or at the place of the carousel. -/
def Tuning.start (k : Tuning F) : Nat := if k.takeFromFeed then k.position - 1 else 35
/-- The posts that `select_videos` may choose from. -/
def pool (r : Request F) (k : Tuning F) (ex : List Int) (kept extras : List (Late F)) : List (Late F) :=
  (kept.drop k.start ++ extras).filter fun p => allowed r p.post && !seen r p.post && p.safe k && p.unlabelled ex

def Late.md5s (p : Late F) : List String := p.facts.hashes.getD []
/-- `shows_carousel_video`: the carousel has this post, or a video with the same media id or a shared hash. -/
def shows (carousel : List (Late F)) (p : Late F) : Bool := carousel.any fun v =>
  v.facts.tweet_id == p.facts.tweet_id || v.facts.media.any (p.facts.media == some ·) || v.md5s.any fun h => p.md5s.any (· == h)

/-- **What `VideoCarouselFilter` makes of a list**: kept, removed, and the carousel. `pick` is `select_videos`. -/
def carouselStep (r : Request F) (k : Tuning F) (ex : List Int) (pick : List (Late F) → List (Late F) → List (Late F)) (cs : List (Late F)) :
    (List (Late F) × List (Late F)) × List (Late F) :=
  let kept := cs.filter fun c => !c.facts.extra
  let extras := cs.filter (·.facts.extra)
  let carousel := pick (pool r k ex kept extras) (kept.take k.start)
  (if k.takeFromFeed then (kept.filter fun p => !shows carousel p, extras ++ kept.filter (shows carousel)) else (kept, extras), carousel)

/-- `select_videos` returns posts for these arguments, with no side effect. Which posts is open, so `pick` can be any function. -/
structure Picks (P : Picker F) (fs : List (String × Val F)) (k : Tuning F) (pick : List (Late F) → List (Late F) → List (Late F)) : Prop where
  value : isRef (P.scoring (queryV fs)) = false
  select : ∀ a b s, P.select [.val (encs a), .val (encs b), .val (P.scoring (queryV fs)), .val (.bool k.authorDedupe), .val (usz k.levels),
    .val (optV .flt (if k.embeddingDedupe then some k.threshold else none))] s = .ok (encs (pick a b)) s

/-! ## The functions that it calls -/

theorem joinLists_hashes (h : Option (List String)) : joinLists (h.toList.map fun l => (.list (l.map .str) : Val F)) = some ((h.getD []).map .str) := by
  cases h <;> simp [joinLists]

theorem md5_run (fm : FloatModel F) (p : Late F) (s : Env F) : md5Fn fm [.val p.enc] s = .ok (.list (p.md5s.map .str)) s := by
  simp [md5Fn, Src.md5Hashes, rust, flattenMeth, joinLists_hashes, -List.map_map]
  rw [mapF_eq _ .str id .str]
  · simp [rust, Late.md5s]
  · intro x _; simp [rust, asStrFn]

theorem shows_run (fm : FloatModel F) (carousel : List (Late F)) (p : Late F) (s : Env F) :
    showsFn fm [.val p.enc, .val (encs carousel)] s = .ok (.bool (shows carousel p)) s := by
  simp [showsFn, Src.showsCarouselVideo, rust, encs, -List.map_map]
  rw [anyF_eq _ Late.enc fun v => v.facts.tweet_id == p.facts.tweet_id || v.facts.media.any (p.facts.media == some ·) || v.md5s.any fun h => p.md5s.any (· == h)]
  · simp [rust, shows]
  · intro v _
    have inner : ∀ s : Env F, ∀ f : Fun F, (∀ x ∈ v.md5s, f [.str x] s = .ok (.bool (p.md5s.any (· == x))) s) →
        anyF f (v.md5s.map .str) s = .ok (.bool (v.md5s.any fun h => p.md5s.any (· == h))) s := fun s f h => anyF_eq f .str _ s _ h
    have hash : ∀ (x : String) (s : Env F) (f : Fun F), (∀ y ∈ p.md5s, f [.str y] s = .ok (.bool (y == x)) s) →
        anyF f (p.md5s.map .str) s = .ok (.bool (p.md5s.any (· == x))) s := fun x s f h => anyF_eq f .str _ s _ h
    cases h1 : v.facts.tweet_id == p.facts.tweet_id
    · cases h2 : v.facts.media with
      | none =>
        simp [rust, h1, h2, md5_run]
        rw [inner]
        · rfl
        · intro x _
          simp [rust, md5_run]
          rw [hash]
          · rfl
          · intro y _; simp [rust]; rfl
      | some m =>
        have e : valEq fm (optV u64 p.facts.media) (.some (u64 m)) = some (p.facts.media == some m) := valEq_optU64 fm p.facts.media (some m)
        cases h3 : p.facts.media == some m
        · simp [rust, h1, h2, h3, e, md5_run]
          rw [inner]
          · rfl
          · intro x _
            simp [rust, md5_run]
            rw [hash]
            · rfl
            · intro y _; simp [rust]; rfl
        · simp [rust, h1, h2, h3, e]
    · simp [rust, h1]

section
variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)}

theorem late_seen (fm : FloatModel F) (p : Late F) (s : Env F) :
    TopKProof.wasSeenFn fm [.val (.set (r.seen_carousel_video_ids.map u64)), .val p.enc] s = .ok (.bool (seen r p.post)) s := by
  have o : ∀ s, TopKProof.originalIdFn fm [.val p.enc] s = .ok (u64 p.original) s := late_original fm p
  show _ = Res.ok (Val.bool (r.seen_carousel_video_ids.contains p.facts.tweet_id || r.seen_carousel_video_ids.contains p.original)) s
  cases h : r.seen_carousel_video_ids.contains p.facts.tweet_id <;>
    simp [TopKProof.wasSeenFn, TopKProof.Src.wasSeen, rust, o, TopKProof.containsV_u64, TopKProof.keysOk_u64, h] <;> simp_all

theorem late_allowed (fm : FloatModel F) (p : Late F) (s : Env F) (l : Nat) (h : Bridge.find "allowed_source" s = some (l, FiveProof.allowedV r fs)) :
    TopKProof.allowedCall fm [.val p.enc] s = .ok (.bool (allowed r p.post)) s := by
  unfold allowed
  rw [show p.post.retrieval_sources = p.facts.sources from rfl]
  generalize hm : (r.enable_video_carousel_moe_only && !r.enable_sid_source) = m at *
  simp only [FiveProof.allowedV, hm] at h
  generalize hp : r.enable_video_carousel_popular_only = b at *
  cases hb : m || b with
  | false =>
    simp at hb
    simp [TopKProof.allowedCall, TopKProof.callClosure, TopKProof.Src.allowedSource, TopKProof.unitMatch, TopKProof.rewrite, TopKProof.unitArms, TopKProof.isRead,
      TopKProof.endsInClosure, h, rust, hb.1, hb.2]
  | true =>
    simp [TopKProof.allowedCall, TopKProof.callClosure, TopKProof.Src.allowedSource, TopKProof.unitMatch, TopKProof.rewrite, TopKProof.unitArms, TopKProof.isRead,
      TopKProof.endsInClosure, h, rust]
    rw [anyF_eq _ Source.enc (fun s => s.served == moe && m || s.served == popular && b)]
    · simp [rust]
    · intro x _
      by_cases h : x.served = popular <;> by_cases h' : x.served = moe <;> simp_all [rust, TopKProof.enums, moe, popular]

theorem contains_i32 (fm : FloatModel F) (xs : List Int) (n : Int) : containsV fm (xs.map i32V) (.int .i32 n) = xs.contains n :=
  contains_map fm i32V (fun a b => eqTrue_int fm .i32 a b) xs n
theorem keysOk_i32 (fm : FloatModel F) (xs : List Int) (n : Int) : keysOk fm (xs.map i32V) (.int .i32 n) = true :=
  keysOk_map fm i32V (fun a b => by simp [i32V, valEq, unify]) xs n

/-! ## The body -/

/-- The variables when the body ends. -/
def carouselEnd (fs' : List (String × Val F)) (cs : List (Late F)) : Env F := [("candidates", encs cs), ("query", queryV fs'), ("self", me)]

/-- The fields of the request after the `set`. A cell that has a value keeps it. -/
def stored (fs : List (String × Val F)) (cell : Option (Val F)) (carousel : List (Late F)) : List (String × Val F) := match cell with
  | none => (setAssoc "video_carousel" (.some (encs carousel)) fs).getD fs
  | some _ => fs

theorem setAssoc_ok {α : Type} (n : String) (w : α) {fs : List (String × α)} {v : α} (h : assoc n fs = some v) : ∃ gs, setAssoc n w fs = some gs := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    obtain ⟨x, u⟩ := f
    simp only [assoc] at h
    by_cases e : x = n
    · exact ⟨(x, w) :: fs, by simp [setAssoc, e]⟩
    · rw [ite_eq_right e] at h
      obtain ⟨gs, g⟩ := ih h
      exact ⟨(x, u) :: gs, by simp [setAssoc, e, g]⟩
theorem set_run (fm : FloatModel F) {fs : List (String × Val F)} {cell : Option (Val F)} (h : assoc "video_carousel" fs = some (optV id cell))
    (carousel : List (Late F)) (s : Env F) (at_ : atLevel 1 s = some (queryV fs)) (same : setLevel 1 (queryV fs) s = s) :
    setMeth fm [.val (.ref 1 [.fld "video_carousel"]), .val (.list (carousel.map Late.enc))] s =
      .ok (.bool cell.isNone) (setLevel 1 (queryV (stored fs cell carousel)) s) := by
  cases cell with
  | none =>
    obtain ⟨gs, g⟩ := setAssoc_ok "video_carousel" (.some (encs carousel)) h
    simp [setMeth, readPl, writePl, at_, queryV, readP, writeP, h, optV, stored, g, need, Res.bind]
  | some v =>
    simp only [setMeth, readPl, at_, queryV, readP, h, optV, Option.bind_some, id]
    exact congrArg _ same.symm
theorem place_query (l : Nat) (fs : List (String × Val F)) : varPlace l (queryV fs) = (l, []) := rfl

theorem wrap_small (n : Nat) (h : n < 2 ^ 32) : wrap .usize (n : Int) = n := by
  simp only [wrap, IntTy.lo, IntTy.hi]; omega
theorem min_usz (fm : FloatModel F) (a b : Nat) (s : Env F) : M.min fm (usz a) [.val (usz b)] s = .ok (usz (min a b)) s := by
  simp only [M.min, usz, unify, ite_true, Option.map_some, need]
  congr 2
  by_cases h : b < a
  · rw [ite_eq_left (by omega), Nat.min_eq_right (by omega)]
  · rw [ite_eq_right (by omega), Nat.min_eq_left (by omega)]

theorem prefix_run (vs : List (Val F)) (n : Nat) (s : Env F) (h : n ≤ vs.length) :
    prefixFn [.val (.list vs), .val (usz n)] s = .ok (.list (vs.take n)) s := by
  simp only [prefixFn, usz, Int.toNat_natCast, ite_eq_left h]
theorem skip_run (vs : List (Val F)) (n : Nat) (s : Env F) : skipMeth [.val (.list vs), .val (usz n)] s = .ok (.list (vs.drop n)) s := rfl
theorem saturating_run (n : Nat) (s : Env F) : saturatingMeth [.val (.int .usize (n : Int)), .val (.int .lit 1)] s = .ok (usz (n - 1)) s := rfl
theorem saturating_usz (n : Nat) (s : Env F) : saturatingMeth [.val (usz n), .val (.int .lit 1)] s = .ok (usz (n - 1)) s := rfl
theorem then_false (m : Bool) (f : Fun F) (s : Env F) : thenMeth [.val (.bool false), .fn m f] s = .ok .none s := rfl
theorem then_true (m : Bool) (f : Fun F) (s : Env F) : thenMeth [.val (.bool true), .fn m f] s = (f [] s).bind fun v s => .ok (.some v) s := rfl
theorem value_run (f : Val F → Val F) (v : Val F) (s : Env F) : valueFn f [.val v] s = .ok (f v) s := rfl

theorem carousel_body {fm : FloatModel F} (a : Asks fs ps r noVideos k cell) {P : Picker F} {pick : List (Late F) → List (Late F) → List (Late F)} (h : Picks P fs k pick)
    (cs : List (Late F)) : ∃ b, carouselBody = .fn "filter" (.cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil)))
        (.cons (.param (.var "candidates") (.ty "Vec" (.cons (.ty "PostCandidate" .nil) .nil))) .nil))) (.ty "FilterResult" (.cons (.ty "PostCandidate" .nil) .nil)) b ∧
      eval { carouselCtx fm P with clos := [], self := "Self" } b [("candidates", encs cs), ("query", queryV fs), ("self", me)] =
        let out := carouselStep r k (P.excluded (queryV fs)) pick cs
        .ok (filterV out.1) (carouselEnd (stored fs cell out.2) cs) := by
  refine ⟨_, rfl, ?_⟩
  have w := a.wants.params
  have w1 := wrap_small _ a.small.1
  have w2 := wrap_small _ a.small.2
  simp [carouselCtx, prefixName, lateConsts_eq, rust, w, me, encs, -List.map_map, -List.map_take, -List.map_drop]
  rw [splitF_eq _ Late.enc (·.facts.extra)]
  · generalize hk : cs.filter (fun c => !c.facts.extra) = kept
    generalize hx : cs.filter (·.facts.extra) = extras
    have start : (if k.takeFromFeed = true then (usz (k.position - 1) : Val F) else usz 35) = usz k.start := by
      unfold Tuning.start; split <;> rfl
    simp [rust, w, w1, w2, a.takeFromFeed, a.position, a.highRisk, a.mediumRisk, a.wants.seen, value_run, TopKProof.allowedName, FiveProof.allowed_on a.wants, highRisk, mediumRisk, skip_run,
      min_usz, prefix_run, Nat.min_le_right, saturating_run, saturating_usz, start, -List.map_map, -List.map_take, -List.map_drop]
    rw [← List.map_drop, ← List.map_append, splitF_eq _ Late.enc fun p => allowed r p.post]
    · simp [rust, -List.map_map, -List.map_take, -List.map_drop, -List.map_append, -List.filter_append, -List.filter_filter]
      rw [splitF_eq _ Late.enc fun p => !seen r p.post]
      · simp [rust, -List.map_map, -List.map_take, -List.map_drop, -List.map_append, -List.filter_append, -List.filter_filter]
        rw [splitF_eq _ Late.enc (Late.safe k)]
        · simp [rust, -List.map_map, -List.map_take, -List.map_drop, -List.map_append, -List.filter_append, -List.filter_filter]
          rw [splitF_eq _ Late.enc (Late.unlabelled (P.excluded (queryV fs)))]
          · have above : (kept.map Late.enc).take (min k.start kept.length) = (kept.take k.start).map Late.enc := by
              rw [List.map_take, List.take_eq_take_iff, List.length_map]; omega
            have from_ : (((((kept.drop k.start ++ extras).filter fun p => allowed r p.post).filter fun p => !seen r p.post).filter (Late.safe k)).filter
                (Late.unlabelled (P.excluded (queryV fs)))) = pool r k (P.excluded (queryV fs)) kept extras := by
              simp only [pool, List.filter_filter]
              refine List.filter_congr fun p _ => ?_
              cases allowed r p.post <;> cases seen r p.post <;> cases p.safe k <;> cases p.unlabelled (P.excluded (queryV fs)) <;> rfl
            rw [from_, above]
            have sel := h.select (pool r k (P.excluded (queryV fs)) kept extras) (kept.take k.start)
            have out : carouselStep r k (P.excluded (queryV fs)) pick cs = (if k.takeFromFeed then
                (kept.filter fun p => !shows (pick (pool r k (P.excluded (queryV fs)) kept extras) (kept.take k.start)) p,
                  extras ++ kept.filter (shows (pick (pool r k (P.excluded (queryV fs)) kept extras) (kept.take k.start)))) else (kept, extras),
                pick (pool r k (P.excluded (queryV fs)) kept extras) (kept.take k.start)) := by subst hk hx; rfl
            rw [out]
            generalize pick (pool r k (P.excluded (queryV fs)) kept extras) (kept.take k.start) = carousel at sel ⊢
            have written := set_run fm a.cell carousel
            cases hd : k.embeddingDedupe <;> cases ht : k.takeFromFeed <;> simp [hd, rust, encs, -List.map_map, -List.map_take] at sel <;>
              simp [rust, w, w2, value_run, h.value, a.authorDedupe, a.levels, a.embeddingDedupe, a.threshold, hd, ht, then_false, then_true, sel, -List.map_map, -List.map_take, -List.map_drop, -List.map_append, -List.filter_append, -List.filter_filter]
            all_goals try
              rw [splitF_eq _ Late.enc (shows carousel) _ _ fun p _ => by simp [rust]; rw [shows_run]; simp [rust]]
              simp [rust, -List.map_map, -List.map_take, -List.map_drop, -List.map_append, -List.filter_append, -List.filter_filter]
            all_goals simp only [place_query, List.nil_append]; rw [written _ rfl rfl]; simp [rust, carouselEnd, filterV, encs, setLevel, me]
          · intro p _
            simp [rust]
            rw [anyF_eq _ Label.enc fun l => (P.excluded (queryV fs)).contains l.kind]
            · simp [rust, Late.unlabelled]
            · intro l _
              simp [rust, Label.enc, contains_i32, keysOk_i32]
        · intro p _
          unfold Late.safe
          cases e : p.facts.verdict with
          | none => cases k.highRisk <;> cases k.mediumRisk <;> simp [rust, e, highRisk, mediumRisk]
          | some v => by_cases e1 : v = "BrandSafetyVerdict::HighRisk" <;> by_cases e2 : v = "BrandSafetyVerdict::MediumRisk" <;> simp [rust, e, e1, e2, ctorV, highRisk, mediumRisk]
      · intro p _; simp [rust, a.wants.seen, late_seen]
    · intro p _
      simp [rust]
      rw [late_allowed (r := r) (fs := fs) fm p _ _ rfl]
      simp [rust]
  · intro c _; simp [rust]
end
end LateSelectionProof
