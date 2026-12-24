import CarouselSelectionProof.Facts

/-!
`VideoCarouselFilter` with the parsed `select_videos` in it.

`LateSelectionProof` proves what the parsed filter does if `select_videos` returns some posts, for any function `pick` that says which (`Picks`). Here the picker is the parsed
`select_videos`, and `choose` says which posts it returns.

There are two ways, because `Picks` asks for an answer on every list of posts that the late filters can read, and `select_videos` reads ten fields more.

* `filter_source` asks for these fields only of the posts in the pool. Its proof is that of `LateSelectionProof.carousel_body`, with one hypothesis changed: what `select_videos`
  returns is asked for at the one pool and the one feed that the filter passes to it.
* `guarded_picks` makes an instance of `Picks` for the theorems about the whole request. `Parts.guarded` is the parsed function where the posts have the fields. Elsewhere it
  returns no video, which says nothing about upstream.
-/
namespace CarouselSelectionProof
open Bridge SelectorProof
open LateSelectionProof
open PageProof (queryV)
open TopKProof (Request TotalLaws allowed seen)
variable {F : Type}

/-- The switches of `select_videos`, as the filter makes them from the feature switches of the request. -/
def rule (k : Tuning F) : Rule F := { byAuthor := k.authorDedupe, levels := k.levels, threshold := if k.embeddingDedupe then some k.threshold else none }
def posts (cs : List (Clip F)) : List (Late F) := cs.map Clip.post
theorem enc_posts (cs : List (Clip F)) : encs (posts cs) = .list (cs.map Clip.enc) := congrArg Val.list List.map_map
/-- Posts that have the fields are clips. -/
theorem lift (l : List (Late F)) (h : ∀ p ∈ l, ∃ d : Details F, d.In p.fields) : ∃ cs : List (Clip F), posts cs = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p l ih =>
    obtain ⟨cs, e⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨d, i⟩ := h p List.mem_cons_self
    exact ⟨⟨p, d, i⟩ :: cs, congrArg (p :: ·) e⟩

/-- What the filter passes to `select_videos`: the pool, the feed above, the scoring and the switches. -/
def asks (P : Picker F) (fs : List (String × Val F)) (k : Tuning F) (from_ above : List (Late F)) : List (Arg F) :=
  [.val (encs from_), .val (encs above), .val (P.scoring (queryV fs)), .val (.bool k.authorDedupe), .val (usz k.levels),
    .val (optV .flt (if k.embeddingDedupe then some k.threshold else none))]

section
variable {fs ps : List (String × Val F)} {r : Request F} {noVideos : Bool} {k : Tuning F} {cell : Option (Val F)}

/-! ## The filter -/

/-- `LateSelectionProof.carousel_body`, where `select_videos` has to answer only the call that the filter makes. -/
theorem filter_body {fm : FloatModel F} (a : Asks fs ps r noVideos k cell) {P : Picker F} (value : isRef (P.scoring (queryV fs)) = false) (cs carousel : List (Late F))
    (select : ∀ kept extras, cs.filter (fun c => !c.facts.extra) = kept → cs.filter (·.facts.extra) = extras → ∀ s, P.select (asks P fs k (pool r k (P.excluded (queryV fs)) kept extras)
      (kept.take k.start)) s = .ok (encs carousel) s) : ∃ b, carouselBody = .fn "filter" (.cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil)))
        (.cons (.param (.var "candidates") (.ty "Vec" (.cons (.ty "PostCandidate" .nil) .nil))) .nil))) (.ty "FilterResult" (.cons (.ty "PostCandidate" .nil) .nil)) b ∧
      eval { carouselCtx fm P with clos := [], self := "Self" } b [("candidates", encs cs), ("query", queryV fs), ("self", me)] =
        let out := carouselStep r k (P.excluded (queryV fs)) (fun _ _ => carousel) cs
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
            have sel := select kept extras hk hx
            unfold asks at sel
            have out : carouselStep r k (P.excluded (queryV fs)) (fun _ _ => carousel) cs = (if k.takeFromFeed then
                (kept.filter fun p => !shows carousel p, extras ++ kept.filter (shows carousel)) else (kept, extras), carousel) := by subst hk hx; rfl
            rw [out]
            have written := set_run fm a.cell carousel
            cases hd : k.embeddingDedupe <;> cases ht : k.takeFromFeed <;> simp [hd, rust, encs, -List.map_map, -List.map_take] at sel <;>
              simp [rust, w, w2, value_run, value, a.authorDedupe, a.levels, a.embeddingDedupe, a.threshold, hd, ht, then_false, then_true, sel, -List.map_map, -List.map_take, -List.map_drop, -List.map_append, -List.filter_append, -List.filter_filter]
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

section
variable {fm : FloatModel F} (a : Asks fs ps r noVideos k cell) {P : Picker F} (value : isRef (P.scoring (queryV fs)) = false) (cs carousel : List (Late F))
  (select : ∀ kept extras, cs.filter (fun c => !c.facts.extra) = kept → cs.filter (·.facts.extra) = extras → ∀ s, P.select (asks P fs k (pool r k (P.excluded (queryV fs)) kept extras)
    (kept.take k.start)) s = .ok (encs carousel) s)
include a value select
theorem filter_run_at (s : Env F) : carouselFn fm P [.val me, .val (queryV fs), .val (encs cs)] s = .ok (filterV (carouselStep r k (P.excluded (queryV fs)) (fun _ _ => carousel) cs).1) s := by
  obtain ⟨b, hb, he⟩ := filter_body (fm := fm) a value cs carousel select
  unfold carouselFn
  rw [hb]
  simp [rust, me, encs] at he ⊢
  rw [he]
  simp [rust, carouselEnd]
theorem filter_writes_at (s : Env F) : queryAfter (carouselCtx fm P) carouselBody [.val me, .val (queryV fs), .val (encs cs)] s =
    some (queryV (stored fs cell (carouselStep r k (P.excluded (queryV fs)) (fun _ _ => carousel) cs).2)) := by
  obtain ⟨b, hb, he⟩ := filter_body (fm := fm) a value cs carousel select
  rw [hb]
  simp [queryAfter, rust, me, encs] at he ⊢
  rw [show eval (carouselCtx fm P) b _ = _ from he]
  rfl
end

/-- The filter's picker with the parsed `select_videos`. `excluded_safety_labels` and `CarouselScoring::from_query` stay arbitrary. -/
def Parts.picker (P : Parts F) (excluded : Val F → List Int) (scoring : Val F → Val F) : Picker F := { excluded, scoring, select := P.select }

/-- The posts that stay in the feed if none is taken out, and the extras. -/
def feedOf (cs : List (Late F)) : List (Late F) := cs.filter fun c => !c.facts.extra
def extrasOf (cs : List (Late F)) : List (Late F) := cs.filter (·.facts.extra)

section
variable (a : Asks fs ps r noVideos k cell) {P : Parts F} (hS : StableSort P.stable) (T : TotalLaws P.fm) (excluded : Val F → List Int) (scoring : Val F → Val F) {score : Late F → F}
  (h : Scores P (scoring (queryV fs)) score) (cs : List (Late F))
include a hS T h

/-- **The parsed filter around the parsed `select_videos`.** `clips` are the posts of the pool, with the fields that only `select_videos` reads. No list of picks is assumed. The
carousel is `choose` of the pool, next to the part of the feed that stays above. The filter returns what `carouselStep` says for it, and writes it to the empty cell of the request. -/
theorem filter_source (clips : List (Clip F)) (all : posts clips = pool r k (excluded (queryV fs)) (feedOf cs) (extrasOf cs)) (s : Env F) :
    let carousel := posts (choose P.fm P.root (rule k) ((feedOf cs).take k.start) score clips)
    carouselFn P.fm (P.picker excluded scoring) [.val me, .val (queryV fs), .val (encs cs)] s =
        .ok (filterV (carouselStep r k (excluded (queryV fs)) (fun _ _ => carousel) cs).1) s ∧
      queryAfter (carouselCtx P.fm (P.picker excluded scoring)) carouselBody [.val me, .val (queryV fs), .val (encs cs)] s = some (queryV (stored fs cell carousel)) := by
  intro carousel
  have select : ∀ kept extras, cs.filter (fun c => !c.facts.extra) = kept → cs.filter (·.facts.extra) = extras → ∀ s,
      (P.picker excluded scoring).select (asks (P.picker excluded scoring) fs k (pool r k (excluded (queryV fs)) kept extras) (kept.take k.start)) s = .ok (encs carousel) s := by
    intro kept extras h1 h2 s
    subst h1 h2
    have e : encs (pool r k (excluded (queryV fs)) (feedOf cs) (extrasOf cs)) = .list (clips.map Clip.enc) := by rw [← all, enc_posts]
    have run := select_run h hS T (rule k) ((feedOf cs).take k.start) clips s
    rw [← e] at run
    exact Eq.trans run (congrArg (fun v => Res.ok v s) (enc_posts _).symm)
  exact ⟨filter_run_at a (P := P.picker excluded scoring) h.value cs carousel select s, filter_writes_at a (P := P.picker excluded scoring) h.value cs carousel select s⟩

/-- The same if every post of the list has the ten fields, whether or not it gets into the pool. -/
theorem filter_complete (full : ∀ p ∈ cs, ∃ d : Details F, d.In p.fields) : ∃ clips : List (Clip F), posts clips = pool r k (excluded (queryV fs)) (feedOf cs) (extrasOf cs) ∧ ∀ s,
    carouselFn P.fm (P.picker excluded scoring) [.val me, .val (queryV fs), .val (encs cs)] s =
      .ok (filterV (carouselStep r k (excluded (queryV fs)) (fun _ _ => posts (choose P.fm P.root (rule k) ((feedOf cs).take k.start) score clips)) cs).1) s := by
  obtain ⟨clips, e⟩ := lift (pool r k (excluded (queryV fs)) (feedOf cs) (extrasOf cs)) fun p hp => by
    refine full p ?_
    unfold pool at hp
    rcases List.mem_append.mp (List.mem_filter.mp hp).1 with m | m
    · exact (List.mem_filter.mp (List.mem_of_mem_drop m)).1
    · exact (List.mem_filter.mp m).1
  exact ⟨clips, e, fun s => (filter_source a hS T excluded scoring h cs clips e s).1⟩
end

/-! ## `Picks` -/

open Classical in
/-- The parsed `select_videos` on posts that have its fields. On others it returns no video, so that it answers every call. **Upstream has no such test.** -/
noncomputable def Parts.guarded (P : Parts F) (as : List (Arg F)) (s : Env F) : Res F (Val F) :=
  if ∃ (cs : List (Clip F)) (rest : List (Arg F)), as = .val (.list (cs.map Clip.enc)) :: rest then P.select as s else .ok (.list []) s
/-- **Where the posts have the fields it is the parsed function.** -/
theorem guarded_eq (P : Parts F) (cs : List (Clip F)) (rest : List (Arg F)) (s : Env F) :
    P.guarded (.val (.list (cs.map Clip.enc)) :: rest) s = P.select (.val (.list (cs.map Clip.enc)) :: rest) s := ite_eq_left ⟨cs, rest, rfl⟩

open Classical in
/-- What it picks. -/
noncomputable def Parts.pick (P : Parts F) (k : Tuning F) (score : Late F → F) (from_ above : List (Late F)) : List (Late F) :=
  if h : ∃ cs : List (Clip F), cs.map Clip.enc = from_.map Late.enc then posts (choose P.fm P.root (rule k) above score h.choose) else []

/-- **`Picks` for the parsed `select_videos`.** With it `LateSelectionProof.carousel_run`, `runner_late` and all that follows from them hold for this picker. -/
theorem guarded_picks {P : Parts F} (hS : StableSort P.stable) (T : TotalLaws P.fm) (excluded : Val F → List Int) (scoring : Val F → Val F) {score : Late F → F}
    (h : Scores P (scoring (queryV fs)) score) : Picks { excluded, scoring, select := P.guarded } fs k (P.pick k score) where
  value := h.value
  select := by
    intro from_ above s
    unfold Parts.pick
    by_cases c : ∃ cs : List (Clip F), cs.map Clip.enc = from_.map Late.enc
    · rw [dite_eq_left c]
      have run := select_run h hS T (rule k) above c.choose s
      rw [← guarded_eq, c.choose_spec] at run
      exact Eq.trans run (congrArg (fun v => Res.ok v s) (enc_posts _).symm)
    · rw [dite_eq_right c]
      refine ite_eq_right ?_
      rintro ⟨cs, rest, e⟩
      have e := (List.cons.inj e).1
      injection e with e
      injection e with e
      exact c ⟨cs, e.symm⟩

/-- On clips, `Parts.pick` is `choose`: the values are the same. -/
theorem pick_posts {P : Parts F} (hS : StableSort P.stable) (T : TotalLaws P.fm) {sv : Val F} {score : Late F → F} (h : Scores P sv score) (cs : List (Clip F)) (above : List (Late F)) :
    encs (P.pick k score (posts cs) above) = encs (posts (choose P.fm P.root (rule k) above score cs)) := by
  have h1 := (guarded_picks (fs := []) (k := k) hS T (fun _ => []) (fun _ => sv) h).select (posts cs) above []
  have h2 := select_run h hS T (rule k) above cs []
  rw [← guarded_eq, ← enc_posts, ← enc_posts] at h2
  exact (Res.ok.inj (Eq.trans h1.symm h2)).1
end
end CarouselSelectionProof
