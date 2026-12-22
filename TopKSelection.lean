import TopKProof.Select
import TopKProof.Run
import TopKProof.Delivered
import TopKProof.Composed

/-!
# What `TopKScoreSelector::select` returns

`home-mixer/selectors/top_k_score_selector.rs` replaces the default `select`. It takes the posts that are
for the video carousel only out of the ranking, sorts the others, selects 50, clears the first group, and
appends copies of the best videos it did not select. The kernel parses that function, the functions it
calls in `video_carousel.rs`, and `Selector::run` from their exact text. The theorems below are about
running them.

* `select_source`: with no NaN among the scores of contenders, the result is `pick`.
* `select_contract`: how many posts there are in each part, where they come from, and in what order.
* `select_order`: ties and missing scores, by position in the input.
* `select_nan`: with a NaN score, a panic or the same result for some order of the contenders.
* `run_source`: `run` returns what `select` does, or panics in one of its statistics calls.
* `not_a_partition` and the theorems after it: what the result is not. `select_counterexamples` says the
  same of the parsed `select`, and `blending_1_false` refutes a published obligation with it.
* `select64`: the same on binary64.
* `select_delivery`, `select_filters`: the selection that `Delivery.lean` and `Filters.lean` assume.
* `select_composition`, `select_response`: the selection stage of `FilterComposition.lean`, and the Scored
  Posts response around it. `composition_needs_flags`: when no choice of its services gives the result.

`TopKProof/Facts.lean` has the separate facts about `pick`. `notes/TopKSelection.md` lists what the
meaning of the Rust assumes.
-/
namespace TopKSelection
open Bridge hiding scoreOf
open SelectorProof TopKProof
variable {F : Type} {W : World F} {q : Request F} {score : Post F → F}

/-! ## 1. `select` -/

/-- The limit is the published constant, 50, and the parsed `size` returns it. -/
theorem limit_source (fm : FloatModel F) (s : Env F) :
    constV fm Bridge.Src.topKCandidates = .some (usz limit) ∧
      callFn { fm, consts := limitConst fm } "Self" TopKProof.Src.size [.val me] s =
        .ok (.some (usz limit)) s := by
  refine ⟨rfl, ?_⟩
  simp [limitConst_eq, rust, TopKProof.Src.size, me]

/-- The parsed `score` reads the `score` field. A missing one counts as negative infinity. -/
theorem score_source (L : Link F) (h : L.score = SelectorOrder.scoreMeth L.fm) :
    Scored L Post.enc (scoreOf L.fm) := by
  refine ⟨fun _ => rfl, fun c s => ?_⟩
  rw [h]
  cases e : c.score <;>
    simp [SelectorOrder.scoreMeth, rust, SelectorProof.Src.score, me, Post.enc, Post.fields, scoreOf, e, optV]

/-- What the theorems need: laws of comparison, the documented contracts of the two library sorts, the
parsed `score`, and carousel scores that are numbers. -/
structure Laws (W : World F) (q : Request F) (score : Post F → F) : Prop where
  float : FloatLaws W.sel.fm
  total : TotalLaws W.sel.fm
  stable : StableSort W.sel.stable
  unstable : UnstableSort W.sel.unstable
  read : W.sel.score = SelectorOrder.scoreMeth W.sel.fm
  carousel : Scores W q score

/-- The arguments of `select`. -/
def args (q : Request F) (cs : List (Post F)) : List (Arg F) :=
  [.val me, .val q.enc, .val (.list (cs.map Post.enc))]

/-- **The parsed `TopKScoreSelector::select` returns `pick`**, for any posts, any request, any size of
candidate and any library sorts that keep their contracts. It calls the parsed `Selector::sort`. Only
scores of posts that compete for the 50 places must not be NaN. -/
theorem select_source (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false)
    (hf : (contenders q cs).length < W.sel.fuel) :
    W.select (args q cs) s = .ok (picked (pick W.sel.fm score q cs)) s :=
  select_of_sort h.carousel h.total h.stable cs _ s fun s =>
    (SelectorOrder.sort_source s h.float h.stable h.unstable (score_source W.sel h.read) _ hn hf).1

/-- **What that result is.** `selected` is `first` and then `extra`.
1. `first` has 50 posts, or all contenders if there are fewer.
2. `first` and `non_selected` together hold each input post once. The only change is that a post for the
   carousel only has lost its score and has its flag set.
3. `first` is in the order of the scores, and ties are in input order. That is `ordered`.
4. No post that competed and lost has a higher score than one in `first`.
5. There are no extras with the carousel off, and otherwise as many as the limit and the eligible posts of
   `non_selected` allow.
6. Each extra is a marked copy of an eligible post that is still in `non_selected`. -/
theorem select_contract (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false)
    (hf : (contenders q cs).length < W.sel.fuel) :
    ∃ first extra rest, W.select (args q cs) s = .ok (picked (first ++ extra, rest)) s ∧
      first.length = min 50 (contenders q cs).length ∧
      (first ++ rest).Perm (cs.map (settle q)) ∧
      first = (ordered W.sel.fm q cs).take 50 ∧
      (∀ a ∈ first, ∀ b ∈ rest, carouselOnly q b = false →
        W.sel.fm.le (scoreOf W.sel.fm b) (scoreOf W.sel.fm a) = true) ∧
      extra.length =
        (if q.carousel then min q.video_carousel_extra_candidates (rest.countP (eligible q)) else 0) ∧
      ∀ e ∈ extra, ∃ d ∈ rest, e = d.mark ∧ allowed q d = true ∧ carouselVideo d = true ∧ seen q d = false := by
  refine ⟨_, _, _, select_source h cs s hn hf, ?_,
    partition (fm := W.sel.fm) (score := score) ordered_perm, rfl, ?_, extras_length _,
    extras_copies _⟩
  · rw [List.length_take, ordered_perm.length_eq]; rfl
  · intro a ha b hb hc
    rcases List.mem_append.mp hb with hb | hb
    · exact first_best h.float hn a ha b hb
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      simp [carouselOnly, Post.clear] at hc

/-- **With a NaN score** among the contenders, the parsed `select` panics, or returns what `pickFrom`
gives for the contenders in some order. So the counts, the partition, the clearing and the choice of
extras hold as before. Nothing is known about which 50 posts come first: see
`SelectorOrder.nan_any_order`. -/
theorem select_nan (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∃ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = true) :
    W.select (args q cs) s = .panic ∨
      ∃ order, order.Perm (contenders q cs) ∧
        W.select (args q cs) s = .ok (picked (pickFrom W.sel.fm score q order cs)) s := by
  rcases SelectorOrder.nan_keeps s h.stable (score_source W.sel h.read) _ hn with e | ⟨order, p, e⟩
  · exact .inl (select_of_panic cs s (sort_env W.sel _ s .none e))
  · exact .inr ⟨order, p, select_of_sort h.carousel h.total h.stable cs order s
      (sort_env W.sel _ s (.some _) e)⟩

/-- **Ties and missing scores**, in terms of what `select` returns. The first 50 are the start of a list of
(post, position in the input) that holds each contender once.
1. A later one never has a higher score, and if the scores are equal it had the later position. This also
   settles ties between posts that are equal as values.
2. After a post without a score come only others without one, or with a score of negative infinity. -/
theorem select_order (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false)
    (hf : (contenders q cs).length < W.sel.fuel) :
    ∃ (l : List (Post F × Nat)) (extra rest : List (Post F)),
      W.select (args q cs) s = .ok (picked ((l.map (·.1)).take 50 ++ extra, rest)) s ∧
      l.Perm (cs.zipIdx.filter (!carouselOnly q ·.1)) ∧
      (l.Pairwise fun a b => W.sel.fm.le (scoreOf W.sel.fm b.1) (scoreOf W.sel.fm a.1) = true ∧
        (W.sel.fm.le (scoreOf W.sel.fm a.1) (scoreOf W.sel.fm b.1) = true → a.2 < b.2)) ∧
      l.Pairwise fun a b => a.1.score = .none → W.sel.fm.le (scoreOf W.sel.fm b.1) W.sel.fm.negInf = true := by
  obtain ⟨l, p, e, o⟩ := ordered_positions h.float hn
  refine ⟨l, extras W.sel.fm score q (leftOver q (ordered W.sel.fm q cs) cs), leftOver q (ordered W.sel.fm q cs) cs,
    ?_, p, o, o.imp fun h e => by simpa [scoreOf, e] using h.1⟩
  rw [← e]
  exact select_source h cs s hn hf

/-! ### The parsed functions that decide about the carousel -/

/-- When the carousel is on, and when posts of the mixture-of-experts source are for it only. -/
theorem switches_source (fm : FloatModel F) (q : Request F) (s : Env F) :
    isEnabledFn fm [.val q.enc] s = .ok (.bool q.carousel) s ∧
    isWantedFn fm [.val q.enc] s = .ok (.bool (q.request_type == "RequestType::ForYou" && q.enable_video_carousel &&
      !q.video_carousel_hidden && !q.is_bottom_request)) s ∧
    moeFn fm [.val q.enc] s = .ok (.bool q.moeCarouselOnly) s ∧
    sidFn fm [.val q.enc] s = .ok (.bool q.enable_sid_source) s :=
  ⟨enabled_eq fm q s, wanted_eq fm q s, moe_eq fm q s, sid_eq fm q s⟩

/-- Which posts are for the carousel only, which are videos for it, and which were seen there. -/
theorem posts_source (fm : FloatModel F) (q : Request F) (c : Post F) (s : Env F) :
    isCarouselOnlyFn fm [.val c.enc, .val (.bool q.moeCarouselOnly)] s = .ok (.bool (carouselOnly q c)) s ∧
    isVideoFn fm [.val c.enc] s = .ok (.bool (carouselVideo c)) s ∧
    wasSeenFn fm [.val (.set (q.seen_carousel_video_ids.map u64)), .val c.enc] s = .ok (.bool (seen q c)) s ∧
    openFn fm [.val c.enc] s = .ok (.flt (openScore fm c)) s :=
  ⟨carouselOnly_eq fm _ c s, video_eq fm c s, seen_eq fm q c s, open_eq fm c s⟩

/-- `rank` compares carousel scores, then video-open predictions, both descending by `total_cmp`. With
the laws of `total_cmp` that is a total preorder, NaN included. -/
theorem rank_source (h : Scores W q score) (a b : Post F) (s : Env F) :
    W.rank [.val (W.scoring q.enc), .val a.enc, .val b.enc] s = .ok (ordV (rankOrd W.sel.fm score a b)) s ∧
    (TotalLaws W.sel.fm → rankOrd W.sel.fm score b a = (rankOrd W.sel.fm score a b).swap ∧
      ∀ c, (rankOrd W.sel.fm score a b != .gt) = true → (rankOrd W.sel.fm score b c != .gt) = true →
        (rankOrd W.sel.fm score a c != .gt) = true) :=
  ⟨rank_eq h a b s, fun T => ⟨rankOrd_swap T score a b, fun c => rankOrd_trans T score a b c⟩⟩

/-! ## 2. `run` -/

/-- **The parsed `Selector::run` around any `select`.** It returns what `select` returned, or panics if one
of the statistics calls does. -/
theorem run_any (P : Probes F) (fm : FloatModel F) (stage : String)
    (select : List (Arg F) → Env F → Res F (Val F)) (q : Request F) (cs a b : List (Val F)) (s : Env F)
    (hc : CountLaw fm a.length)
    (hs : ∀ s, select [.val me, .val q.enc, .val (.list cs)] s = .ok (resultV a b) s) :
    P.run fm select [.val me, .val q.enc, .val (.list cs), .val (ctorV stage)] s =
      orPanic ((do let st ← P.before stage; P.after fm stage st cs.length a.length b.length).map
        fun _ => resultV a b) s := run_eq P fm stage select q.fields cs a b s hc hs

/-- The parsed `len` counts `selected` only. The parsed `is_empty` looks at both lists. -/
theorem length_source (fm : FloatModel F) (a b : List (Val F)) (s : Env F) :
    lenFn fm [.val (resultV a b)] s = .ok (usz a.length) s ∧
    isEmptyFn fm [.val (resultV a b)] s = .ok (.bool (a.isEmpty && b.isEmpty)) s :=
  ⟨len_eq fm a b s, isEmpty_eq fm a b s⟩

/-- **The parsed `Selector::run`** makes these calls around `select`, in this order: `name`,
`type_name_of_val`, `begin`, then `select`, then `finish_with_input` with the number of input posts,
`Span::current`, two records with the lengths of `selected` and `non_selected`, and those of the parsed
`stat`. If none of them panics, it returns what `select` returned. -/
theorem run_source (P : Probes F) (stage : String) (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false)
    (hf : (contenders q cs).length < W.sel.fuel)
    (hc : CountLaw W.sel.fm (pick W.sel.fm score q cs).1.length) :
    P.run W.sel.fm W.select (args q cs ++ [.val (ctorV stage)]) s =
      orPanic ((do
        let stats ← P.before stage
        P.after W.sel.fm stage stats cs.length (pick W.sel.fm score q cs).1.length
          (pick W.sel.fm score q cs).2.length).map fun _ => picked (pick W.sel.fm score q cs)) s := by
  have e := run_eq P W.sel.fm stage W.select q.fields (cs.map Post.enc) ((pick W.sel.fm score q cs).1.map Post.enc)
    ((pick W.sel.fm score q cs).2.map Post.enc) s (by rw [List.length_map]; exact hc)
    fun s => select_source h cs s hn hf
  simp only [List.length_map] at e
  exact e

/-- So statistics never change what is selected. They can only stop it. -/
theorem run_result (P : Probes F) (stage : String) (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false)
    (hf : (contenders q cs).length < W.sel.fuel)
    (hc : CountLaw W.sel.fm (pick W.sel.fm score q cs).1.length) :
    P.run W.sel.fm W.select (args q cs ++ [.val (ctorV stage)]) s = .panic ∨
      P.run W.sel.fm W.select (args q cs ++ [.val (ctorV stage)]) s = W.select (args q cs) s := by
  rw [run_source P stage h cs s hn hf hc, select_source h cs s hn hf]
  generalize (do let stats ← P.before stage; _ : Option Unit) = o
  cases o <;> simp [orPanic]

/-- The two recorded lengths add up to the number of input posts and the number of extras. So they do not
add up to the input when there are extras. -/
theorem recorded (fm : FloatModel F) (cs : List (Post F)) :
    (pick fm score q cs).1.length + (pick fm score q cs).2.length =
      cs.length + (extras fm score q (pick fm score q cs).2).length := counts ordered_perm

/-! ## 3. What the result is not -/

/-- A video for the carousel only. -/
def video (fm : FloatModel F) (x : Option F) : Post F :=
  { tweet_id := 7, score := x, has_video := .some true, video_open_score := .some (fm.lit 5 1), carousel_only := true }

/-- A request with the carousel on. -/
def withCarousel : Request F := { video_carousel_eligible := true, enable_video_carousel := true }

/-- **`selected` and `non_selected` are not a partition of the input.** One post goes in and two come out,
one in each list, so no view of the posts makes them the same collection. And `selected` holds a post for
the carousel only. -/
theorem not_a_partition (fm : FloatModel F) (score : Post F → F) (x : Option F) :
    pick fm score withCarousel [video fm x] = ([(video fm x).clear.mark], [(video fm x).clear]) ∧
    ∀ (D : Type) (view : Post F → D),
      ¬(((pick fm score withCarousel [video fm x]).1 ++ (pick fm score withCarousel [video fm x]).2).map view).Perm
        ([video fm x].map view) := by
  have e : pick fm score withCarousel [video fm x] = ([(video fm x).clear.mark], [(video fm x).clear]) := by
    simp [pick, pickFrom, ordered, contenders, descending, leftOver, extras, ranking, eligible, allowed,
      carouselVideo, seen, carouselOnly, video, withCarousel, Request.carousel, Post.clear, Post.mark]
  refine ⟨e, fun D view p => ?_⟩
  rw [e] at p
  exact absurd p.length_eq (by simp)

/-- `selected` can hold more than 50 posts: 50 ordinary ones and an extra. -/
theorem more_than_fifty (fm : FloatModel F) (score : Post F → F) (x : Option F) :
    (pick fm score withCarousel (List.replicate 50 { tweet_id := 1 } ++ [video fm x])).1.length = 51 := by
  have a : carouselOnly (withCarousel (F := F)) { tweet_id := 1 } = false := by simp [carouselOnly]
  have b : carouselOnly withCarousel (video fm x) = true := by simp [carouselOnly, video]
  have c : contenders withCarousel (List.replicate 50 { tweet_id := 1 } ++ [video fm x]) =
      List.replicate 50 { tweet_id := 1 } := by
    simp [contenders, a, b]
  have l : (ordered fm withCarousel (List.replicate 50 { tweet_id := 1 } ++ [video fm x])).length = 50 := by
    rw [ordered_perm.length_eq, c, List.length_replicate]
  have d : (ordered fm withCarousel (List.replicate 50 { tweet_id := 1 } ++ [video fm x])).drop limit = [] :=
    List.drop_eq_nil_of_le (by rw [l]; exact Nat.le_refl _)
  have f : (List.replicate 50 ({ tweet_id := 1 } : Post F) ++ [video fm x]).filter (carouselOnly withCarousel) =
      [video fm x] := by
    simp [a, b]
  rw [pick, selected_length, l, extras_length, leftOver, d, f]
  simp [eligible, allowed, carouselVideo, seen, video, withCarousel, Request.carousel, Post.clear, limit]

/-- The highest score need not be selected: a post for the carousel only loses its place whatever it
scores, and with the carousel off it is not shown at all. -/
theorem highest_dropped (fm : FloatModel F) (score : Post F → F) (low high : F) :
    pick fm score {} [{ tweet_id := 1, score := .some low }, video fm (.some high)] =
      ([{ tweet_id := 1, score := .some low }], [(video fm (.some high)).clear]) := by
  simp [pick, pickFrom, ordered, contenders, descending, leftOver, extras, carouselOnly, video,
    Request.carousel, Post.clear, limit]

/-- A post without a score is selected if a place is free. -/
theorem missing_selected (fm : FloatModel F) (score : Post F → F) :
    pick fm score {} [{ tweet_id := 1 }] = ([{ tweet_id := 1 }], []) := by
  simp [pick, pickFrom, ordered, contenders, descending, leftOver, extras, carouselOnly, Request.carousel, limit]

/-- Statistics that work, except that `incr` panics, so that a call of it shows. -/
def alarm : Probes F where
  name _ := .some "selector"
  typeName _ := .some "type"
  begin _ := .some []
  finish _ := .some ()
  current _ := .some []
  record _ := .some ()
  receiver _ := .some (.some [])
  labels _ := .some []
  observe _ := .some ()
  incr _ := .none

/-- `result_empty` counts results whose `selected` is empty, even if `non_selected` is not. The parsed
`is_empty` says `false` for this one, and `run` still calls `incr`. -/
theorem empty_counted (h : Laws W ({} : Request F) score) (hc : CountLaw W.sel.fm 0) (hf : 0 < W.sel.fuel)
    (stage : String) (x : Option F) (s : Env F) :
    W.select (args {} [video W.sel.fm x]) s = .ok (picked ([], [(video W.sel.fm x).clear])) s ∧
    isEmptyFn W.sel.fm [.val (picked ([], [(video W.sel.fm x).clear]))] s = .ok (.bool false) s ∧
    alarm.run W.sel.fm W.select (args {} [video W.sel.fm x] ++ [.val (ctorV stage)]) s = .panic := by
  have c : contenders {} [video W.sel.fm x] = [] := by simp [contenders, carouselOnly, video]
  have e : pick W.sel.fm score {} [video W.sel.fm x] = ([], [(video W.sel.fm x).clear]) := by
    simp [pick, pickFrom, ordered, contenders, descending, leftOver, extras, carouselOnly, video,
      Request.carousel, Post.clear]
  have hn : ∀ c ∈ contenders {} [video W.sel.fm x], W.sel.fm.nan (scoreOf W.sel.fm c) = false := by simp [c]
  have hf' : (contenders {} [video W.sel.fm x]).length < W.sel.fuel := by simpa [c] using hf
  refine ⟨by rw [select_source h _ s hn hf', e], isEmpty_eq W.sel.fm [] [_] s, ?_⟩
  rw [run_source alarm stage h _ s hn hf' (by rw [e]; exact hc), e]
  simp [alarm, Probes.before, Probes.after, Probes.stats, orPanic]

/-! ### The same about the parsed `select` -/

/-- **These results are what the parsed `select` returns.**
1. One post in, a copy of it in each list out.
2. 51 posts selected.
3. The higher score is not selected, and the lower one is.
4. A post without a score is selected. -/
theorem select_counterexamples (h : Laws W ({} : Request F) score) (h' : Laws W withCarousel score)
    (x : Option F) (low high : F) (ni : W.sel.fm.nan W.sel.fm.negInf = false) (nl : W.sel.fm.nan low = false)
    (hf : 50 < W.sel.fuel) (s : Env F) :
    W.select (args withCarousel [video W.sel.fm x]) s =
      .ok (picked ([(video W.sel.fm x).clear.mark], [(video W.sel.fm x).clear])) s ∧
    (∃ r, W.select (args withCarousel (List.replicate 50 { tweet_id := 1 } ++ [video W.sel.fm x])) s =
      .ok (picked r) s ∧ r.1.length = 51) ∧
    W.select (args {} [{ tweet_id := 1, score := .some low }, video W.sel.fm (.some high)]) s =
      .ok (picked ([{ tweet_id := 1, score := .some low }], [(video W.sel.fm (.some high)).clear])) s ∧
    W.select (args {} [{ tweet_id := 1 }]) s = .ok (picked ([{ tweet_id := 1 }], [])) s := by
  have v : ∀ (q : Request F) x, carouselOnly q (video W.sel.fm x) = true := fun q x => by simp [carouselOnly, video]
  refine ⟨?_, ⟨_, select_source h' _ s ?_ ?_, more_than_fifty _ _ x⟩, ?_, ?_⟩
  · rw [select_source h' _ s (by simp [contenders, v]) (by simp [contenders, v]; omega), (not_a_partition _ _ x).1]
  · intro c m
    have m := List.mem_filter.mp m
    rcases List.mem_append.mp m.1 with k | k
    · obtain rfl := List.eq_of_mem_replicate k
      exact ni
    · obtain rfl := List.mem_singleton.mp k
      simp [v] at m
  · refine Nat.lt_of_le_of_lt ?_ hf
    simp only [contenders, List.filter_append, List.length_append]
    refine Nat.le_trans (Nat.add_le_add (List.length_filter_le _ _) (Nat.le_of_eq (by simp [v]; rfl))) ?_
    simp
  · rw [select_source h _ s (by simp [contenders, carouselOnly, video, scoreOf, nl])
      (by simp [contenders, carouselOnly, video]; omega), highest_dropped]
  · rw [select_source h _ s (by simp [contenders, carouselOnly, scoreOf, ni])
      (by simp [contenders, carouselOnly]; omega), missing_selected]

/-- The obligation `selection-blending-1`: "TopKScoreSelector returns the 50 highest finite scores in order
plus bounded carousel extras." This asks for less. It leaves out the order and which scores are highest. It
only says that the first part has 50 posts with finite scores, or as many as there are. -/
def Blending1 (finite : F → Bool) (W : World F) (q : Request F) : Prop :=
  ∀ (cs : List (Post F)) (s : Env F), ∃ first extra rest,
    W.select (args q cs) s = .ok (picked (first ++ extra, rest)) s ∧
    extra.length ≤ (if q.carousel then q.video_carousel_extra_candidates else 0) ∧
    first.length = min 50 (cs.countP (·.score.any finite)) ∧ ∀ c ∈ first, c.score.any finite = true

theorem picked_length {a b : List (Post F) × List (Post F)} {s : Env F}
    (h : (Res.ok (picked a) s : Res F (Val F)) = .ok (picked b) s) : a.1.length = b.1.length := by
  simp only [picked, Res.ok.injEq, Val.struct.injEq, List.cons.injEq, Prod.mk.injEq, Val.list.injEq, true_and,
    and_true] at h
  simpa using congrArg List.length h.1

/-- **`selection-blending-1` is false**, for two separate reasons. With the carousel off, take a post with
a finite score and a higher finite score on a post for the carousel only. One is selected, not two. Or take
one post without a score. It is selected. The second needs no carousel post. -/
theorem blending_1_false (h : Laws W ({} : Request F) score) (finite : F → Bool) (low high : F)
    (fl : finite low = true) (fh : finite high = true) (nl : W.sel.fm.nan low = false)
    (ni : W.sel.fm.nan W.sel.fm.negInf = false) (hf : 1 < W.sel.fuel) :
    ¬Blending1 finite W {} ∧
    (∃ cs : List (Post F), (∀ c ∈ cs, c.score.any finite = true) ∧ ∀ s, ∃ r, W.select (args {} cs) s = .ok (picked r) s ∧
      r.1.length < min 50 (cs.countP (·.score.any finite))) ∧
    (∃ cs : List (Post F), (∀ c ∈ cs, carouselOnly {} c = false) ∧ ∀ s, ∃ r, W.select (args {} cs) s = .ok (picked r) s ∧
      ∃ c ∈ r.1, c.score = .none) := by
  have one : ∀ s, W.select (args {} [{ tweet_id := 1, score := .some low }, video W.sel.fm (.some high)]) s =
      .ok (picked ([{ tweet_id := 1, score := .some low }], [(video W.sel.fm (.some high)).clear])) s := fun s => by
    rw [select_source h _ s (by simp [contenders, carouselOnly, video, scoreOf, nl])
      (by simpa [contenders, carouselOnly, video] using hf), highest_dropped]
  have two : ∀ s, W.select (args {} [{ tweet_id := 1 }]) s = .ok (picked ([{ tweet_id := 1 }], [])) s := fun s => by
    rw [select_source h _ s (by simp [contenders, carouselOnly, scoreOf, ni])
      (by simpa [contenders, carouselOnly] using hf), missing_selected]
  refine ⟨fun b => ?_, ⟨_, ?_, fun s => ⟨_, one s, ?_⟩⟩, ⟨_, ?_, fun s => ⟨_, two s, _, List.mem_singleton.mpr rfl, rfl⟩⟩⟩
  · obtain ⟨first, extra, rest, e, he, hl, _⟩ := b [{ tweet_id := 1, score := .some low }, video W.sel.fm (.some high)] []
    have l := picked_length ((one []).symm.trans e)
    simp [video, fl, fh, Request.carousel] at l hl he
    simp [he, hl] at l
  · simp [video, fl, fh]
  · simp [video, fl, fh]
  · simp [carouselOnly]

/-! ## 4. Binary64 -/

/-- A context for binary64 with library sorts `S` and `U`, and carousel scoring as given. -/
def world64 (pow : Float → Float → Float) (size fuel : Nat) (S U : SortFn Float) (scoring : Val Float → Val Float)
    (carouselScore : List (Arg Float) → Env Float → Res Float (Val Float)) : World Float where
  sel := SelectorOrder.link64 pow size fuel S U
  scoring := scoring
  carouselScore := carouselScore

theorem total64 (pow : Float → Float → Float) : TotalLaws (Machine.f64 pow) :=
  ⟨(Machine.totals_float pow).swap, (Machine.totals_float pow).trans⟩

/-- A length as `f64` is `0.0` only for an empty list. -/
theorem count64 (pow : Float → Float → Float) {n : Nat} (h : n < 2 ^ 53) : CountLaw (Machine.f64 pow) n := by
  have o := ForYou.ScoreBounds.ofInt_exact h
  have z : (Float.ofScientific 0 true 1).isFinite = true ∧
      ForYou.Numerics.val (Float.ofScientific 0 true 1) = 0 := by decide +kernel
  simp only [CountLaw, Machine.f64]
  rw [ForYou.ScoreBounds.beq_exact o.1 z.1, o.2, z.2, decide_eq_decide]
  exact Rat.natCast_eq_zero_iff

/-- A score is NaN only if the `score` field holds one. -/
theorem score_nan (pow : Float → Float → Float) (c : Post Float)
    (h : ∀ x, c.score = .some x → x.isNaN = false) :
    (Machine.f64 pow).nan (scoreOf (Machine.f64 pow) c) = false := by
  have : (-(1 / 0) : Float).isNaN = false := by decide +kernel
  cases e : c.score with
  | none => simp [scoreOf, e, Machine.f64, this]
  | some x => simp [scoreOf, e, Machine.f64, h x e]

/-- **The parsed `select` and `run` on binary64**, with infinities and both zeros. What is left to assume
is the contracts of the two library sorts, one number for each post from `CarouselScoring`, and that no
contender has NaN in its `score` field. -/
theorem select64 (pow : Float → Float → Float) (size fuel : Nat) {S U : SortFn Float} (hS : StableSort S)
    (hU : UnstableSort U) (scoring : Val Float → Val Float)
    (carouselScore : List (Arg Float) → Env Float → Res Float (Val Float)) (q : Request Float)
    (score : Post Float → Float) (hc : Scores (world64 pow size fuel S U scoring carouselScore) q score)
    (cs : List (Post Float)) (hn : ∀ c ∈ contenders q cs, ∀ x, c.score = .some x → x.isNaN = false)
    (hf : cs.length < fuel) (he : q.video_carousel_extra_candidates < 2 ^ 52) (s : Env Float) :
    let W := world64 pow size fuel S U scoring carouselScore
    let r := pick (Machine.f64 pow) score q cs
    W.select (args q cs) s = .ok (picked r) s ∧
    ∀ (P : Probes Float) (stage : String),
      P.run (Machine.f64 pow) W.select (args q cs ++ [.val (ctorV stage)]) s =
        orPanic ((do let stats ← P.before stage; P.after (Machine.f64 pow) stage stats cs.length r.1.length r.2.length).map
          fun _ => picked r) s := by
  have h : Laws (world64 pow size fuel S U scoring carouselScore) q score :=
    ⟨SelectorOrder.f64_laws pow, total64 pow, hS, hU, rfl, hc⟩
  have hn' := fun c m => score_nan pow c (hn c m)
  have hf' : (contenders q cs).length < fuel := Nat.lt_of_le_of_lt (List.length_filter_le _ _) hf
  refine ⟨select_source h cs s hn' hf', fun P stage => run_source P stage h cs s hn' hf' (count64 pow ?_)⟩
  have : (pick (Machine.f64 pow) score q cs).1.length ≤ 50 + q.video_carousel_extra_candidates := selected_le
  exact Nat.lt_of_le_of_lt this (by omega)

/-! ## 5. The models of selection elsewhere in this repository -/

/-- **The parsed `select` is the selector of `Delivery.lean`**, on requests whose numbers can be read as
rationals without changing a comparison. `reads_float` gives a condition for binary64. So
`Delivery.selectTopK_shape`, `selectTopK_accounting` and the theorems about the pipeline that use this
selector apply to what the parsed code returns. -/
theorem select_delivery (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false)
    (hf : (contenders q cs).length < W.sel.fuel) {R : F → Rat} {other : Delivery.PQuery}
    {base : List (String × Val F) → Delivery.Cand} (hr : Reads W.sel.fm R score other base q cs) :
    ∃ r, W.select (args q cs) s = .ok (picked r) s ∧
      Delivery.select Delivery.phoenixSelector (queryView other q) (cs.map (view R base)) =
        (r.1.map (view R base), r.2.map (view R base)) :=
  ⟨_, select_source h cs s hn hf, pick_delivery hr⟩

/-- **The hypothesis `XFilters.Selects`** of the filter contracts holds for what the parsed `select`
returns, under any view that hides the three fields it writes. This needs no condition on scores: with a
NaN, a call that returns still selects at most one copy of each post, from the input. -/
theorem select_filters (h : Laws W q score) {D : Type} (view : Post F → D)
    (h1 : ∀ c, view c.clear = view c) (h2 : ∀ c, view c.mark = view c) (s : Env F) :
    ∃ mid : List (Post F) → List (Post F), XFilters.Selects view mid ∧
      ∀ cs, (contenders q cs).length < W.sel.fuel →
        W.select (args q cs) s = .panic ∨ ∃ rest, W.select (args q cs) s = .ok (picked (mid cs, rest)) s := by
  have one : ∀ cs, ∃ out, (∃ rest, ((out ++ rest).map view).Perm (cs.map view)) ∧
      ((contenders q cs).length < W.sel.fuel →
        W.select (args q cs) s = .panic ∨ ∃ rest, W.select (args q cs) s = .ok (picked (out, rest)) s) := by
    intro cs
    by_cases hn : ∃ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = true
    · rcases select_nan h cs s hn with e | ⟨order, p, e⟩
      · exact ⟨[], ⟨cs, .refl _⟩, fun _ => .inl e⟩
      · exact ⟨_, selects_view (fm := W.sel.fm) (score := score) view h1 h2 p, fun _ => .inr ⟨_, e⟩⟩
    · refine ⟨_, selects_view (fm := W.sel.fm) (score := score) view h1 h2 ordered_perm, fun hf => .inr ⟨_,
        select_source h cs s (fun c m => ?_) hf⟩⟩
      exact Bool.eq_false_iff.mpr fun e => hn ⟨c, m, e⟩
  exact ⟨fun cs => (one cs).choose, fun cs => (one cs).choose_spec.1, fun cs => (one cs).choose_spec.2⟩

/-- A view that hides exactly those three fields. -/
def unwritten (c : Post F) : Post F :=
  { c with score := .none, carousel_only := false, video_carousel_extra := false }

theorem unwritten_ok (c : Post F) : unwritten c.clear = unwritten c ∧ unwritten c.mark = unwritten c :=
  ⟨rfl, rfl⟩

/-- **The parsed `select` is the selection stage of `FilterComposition.lean`.** On any request it panics,
which takes a NaN score, or it returns `r` such that `topKSelect` and `unselected` give `r` too. That is for
the services `linked`, which keep the scorers and hydrators of any `V` and fix what the model leaves open.
Its theorems hold for all services, so they apply to `r`. Infinities, signed zeros and NaN are allowed. IDs
must fit `u64`, as the published types ensure. Posts that the model cannot tell apart must have the same
`carousel_only`, which holds if IDs differ: `flags_of_ids`. -/
theorem select_composition (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hf : (contenders q cs).length < W.sel.fuel) (R : Reading W.sel.fm) (other : XFilters.Query)
    (V : FilterComposition.Services) (hi : Ids q cs) (hd : SameFlags R cs) :
    (W.select (args q cs) s = .panic ∧ ∃ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = true) ∨
      ∃ order, ∃ p : order.Perm (contenders q cs),
        let r := pickFrom W.sel.fm score q order cs
        W.select (args q cs) s = .ok (picked r) s ∧
        ((∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false) → r = pick W.sel.fm score q cs) ∧
        FilterComposition.topKSelect (linked R V score q cs order p) (filterQuery other q) (cs.map R.view) =
          r.1.map R.view ∧
        FilterComposition.unselected (linked R V score q cs order p) (filterQuery other q) (cs.map R.view) =
          r.2.map R.view := by
  by_cases hn : ∃ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = true
  · rcases select_nan h cs s hn with e | ⟨order, p, e⟩
    · exact .inl ⟨e, hn⟩
    · have no : ¬∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false := fun k => by
        obtain ⟨c, m, e⟩ := hn
        rw [k c m] at e
        cases e
      exact .inr ⟨order, p, e, fun k => absurd k no, pick_composed R other V hi hd p fun k => absurd k no⟩
  · have hn : ∀ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = false := fun c m =>
      Bool.eq_false_iff.mpr fun e => hn ⟨c, m, e⟩
    exact .inr ⟨_, ordered_perm, select_source h cs s hn hf, fun _ => rfl,
      pick_composed R other V hi hd ordered_perm fun _ => rfl⟩

/-- **The Scored Posts response around the parsed `select`.** Let `cs` be what is left after the filters and
scorers of `FilterComposition.lean`, for any services `V`. Hydrate and filter what the parsed `select`
returns for `cs`, and cut it. That is `scoredPosts` for some services with the scorers and hydrators of `V`.
So every theorem about `scoredPosts` for all services is about this response. Two are given here. No
condition on flags is left: the first filter removes repeated IDs. -/
theorem select_response (h : Laws W q score) (cs : List (Post F)) (s : Env F)
    (hf : (contenders q cs).length < W.sel.fuel) (R : Reading W.sel.fm) (other : XFilters.Query)
    (V : FilterComposition.Services) (hi : Ids q cs) (xs : List XFilters.Cand)
    (hx : FilterComposition.scoreAll V FilterComposition.phoenixScorers (filterQuery other q)
      (XFilters.survivors XFilters.phoenixPre (filterQuery other q) xs) = cs.map R.view) :
    (W.select (args q cs) s = .panic ∧ ∃ c ∈ contenders q cs, W.sel.fm.nan (scoreOf W.sel.fm c) = true) ∨
      ∃ r, W.select (args q cs) s = .ok (picked r) s ∧
        let out := (XFilters.survivors XFilters.phoenixPost (filterQuery other q)
          (FilterComposition.hydrateAll V FilterComposition.phoenixLate (filterQuery other q)
            (r.1.map R.view))).take XFilters.resultSize
        (∃ V' : FilterComposition.Services, V'.on = V.on ∧ V'.reply = V.reply ∧
          FilterComposition.scoredPosts V' (filterQuery other q) xs = out) ∧
        out.length ≤ 35 ∧ (out.map XFilters.Cand.id).Nodup ∧
        ∀ y ∈ out, XFilters.Eligible (filterQuery other q) y ∧ XFilters.Shown (filterQuery other q) y := by
  have ids : (cs.map (·.tweet_id)).Nodup := by
    have u := (XFilters.phoenix_pre_unique (filterQuery other q) xs).1
    have k := congrArg (List.map XFilters.Cand.id) (FilterComposition.score_view V _
      FilterComposition.phoenix_scorers_keep (filterQuery other q)
      (XFilters.survivors XFilters.phoenixPre (filterQuery other q) xs))
    simp only [List.map_map] at k
    change List.map XFilters.Cand.id _ = List.map XFilters.Cand.id _ at k
    rw [← k, hx, List.map_map] at u
    exact List.Pairwise.of_map (S := (· ≠ ·)) UInt64.ofNat (fun a b n e => n (e ▸ rfl)) (by
      rw [List.map_map]; exact u)
  rcases select_composition h cs s hf R other V hi (flags_of_ids R hi.posts ids) with e | ⟨order, p, e, _, t, _⟩
  · exact .inl e
  · refine .inr ⟨_, e, ?_⟩
    have g : FilterComposition.scoredPosts (linked R V score q cs order p) (filterQuery other q) xs =
        (XFilters.survivors XFilters.phoenixPost (filterQuery other q)
          (FilterComposition.hydrateAll V FilterComposition.phoenixLate (filterQuery other q)
            ((pickFrom W.sel.fm score q order cs).1.map R.view))).take XFilters.resultSize := by
      rw [FilterComposition.scoredPosts, XFilters.execute, FilterComposition.phoenixMid,
        (linked_stages R V p _ _ _).1, (linked_stages R V p _ _ _).2, hx, t]
    have c := FilterComposition.scored_posts (linked R V score q cs order p) (filterQuery other q) xs
    rw [g] at c
    exact ⟨⟨linked R V score q cs order p, rfl, rfl, g⟩, c.1, c.2.1, fun y m => ⟨(c.2.2.2.2 y m).1, (c.2.2.2.2 y m).2.1⟩⟩

/-- **Without that condition no services give the parsed result.** Two posts with one ID, one of them for the
carousel only. `XFilters.Cand` has no field for the flag, so they are equal there, and `topKSelect` selects
both or neither. The parsed `select` selects one. This holds for every reading, services and query with the
carousel off. -/
theorem composition_needs_flags (h : Laws W ({} : Request F) score) (R : Reading W.sel.fm)
    (hf : 1 < W.sel.fuel) (s : Env F) :
    let cs : List (Post F) := [{ tweet_id := 7 }, { tweet_id := 7, carousel_only := true }]
    W.select (args {} cs) s = .ok (picked ([{ tweet_id := 7 }], [{ tweet_id := 7, carousel_only := true }])) s ∧
    ∀ (V : FilterComposition.Services) (p : XFilters.Query), XFilters.carouselEnabled p = false →
      FilterComposition.topKSelect V p (cs.map R.view) ≠ [R.view { tweet_id := 7 }] := by
  intro cs
  have ni : W.sel.fm.nan W.sel.fm.negInf = false := by rw [R.nan, R.low]; rfl
  refine ⟨?_, fun V p off e => ?_⟩
  · rw [select_source h _ s (by simp [cs, contenders, carouselOnly, scoreOf, ni])
      (by simpa [cs, contenders, carouselOnly] using hf)]
    simp [cs, pick, pickFrom, ordered, contenders, descending, leftOver, extras, carouselOnly, Request.carousel,
      Post.clear, limit]
  · have b : R.base { tweet_id := 7, carousel_only := true } = R.base { tweet_id := 7 } := by
      rw [← R.base_clear { tweet_id := 7, carousel_only := true }, ← R.base_clear { tweet_id := 7 }]; rfl
    have v : R.view { tweet_id := 7, carousel_only := true } = R.view { tweet_id := 7 } := by
      simp only [Reading.view, b]
    have l := congrArg List.length e
    simp only [cs, List.map_cons, List.map_nil, v, FilterComposition.topKSelect, FilterComposition.pool,
      FilterComposition.extraVideos, off] at l
    generalize R.view { tweet_id := 7 } = c at l
    cases k : FilterComposition.carouselOnly V p c <;>
      simp [k, (FilterComposition.ranked_perm V _).length_eq, FilterComposition.topK] at l

/-! ## 6. The hypotheses can be met -/

/-- A context for binary64 in which every hypothesis above holds: the evaluator's own sort, and a carousel
score of zero for every post. -/
def simple (pow : Float → Float → Float) (fuel : Nat) : World Float :=
  world64 pow 8 fuel sortV sortV (fun _ => .unit) fun _ s => .ok (.flt 0) s

theorem laws_met (pow : Float → Float → Float) (fuel : Nat) (q : Request Float) :
    Laws (simple pow fuel) q fun _ => 0 :=
  ⟨SelectorOrder.f64_laws pow, total64 pow, SelectorOrder.sortV_contracts.1, SelectorOrder.sortV_contracts.2, rfl,
    ⟨rfl, fun _ _ => rfl⟩⟩

/-- A post that competes and a video for the carousel only. The parsed `select` returns both, the second
as an extra, and `Delivery` agrees. -/
theorem delivery_met (pow : Float → Float → Float) (s : Env Float) :
    let cs : List (Post Float) := [{ tweet_id := 1, score := .some 2 }, video (Machine.f64 pow) (.some 3)]
    let V := view ForYou.Numerics.val fun _ => { id := 0 }
    ∃ r, (simple pow 9).select (args withCarousel cs) s = .ok (picked r) s ∧
      r.1.map (·.tweet_id) = [1, 7] ∧ r.2.map (·.tweet_id) = [7] ∧
      Delivery.select Delivery.phoenixSelector
          (queryView { carouselScore := fun _ => 0 } (withCarousel (F := Float))) (cs.map V) =
        (r.1.map V, r.2.map V) := by
  intro cs V
  have c : contenders withCarousel cs = [{ tweet_id := 1, score := .some 2 }] := by
    simp [cs, contenders, carouselOnly, video]
  have l : leftOver withCarousel (ordered (Machine.f64 pow) withCarousel cs) cs =
      [(video (Machine.f64 pow) (.some 3)).clear] := by
    rw [ordered, c]
    simp [cs, leftOver, descending, carouselOnly, video, limit]
  have r : Reads (Machine.f64 pow) ForYou.Numerics.val (fun _ => 0) { carouselScore := fun _ => 0 }
      (fun _ => { id := 0 }) withCarousel cs := by
    apply reads_float
    · rw [c]
      intro a m x e
      obtain rfl := List.mem_singleton.mp m
      cases e
      decide +kernel
    · rw [l]
      intro a m _
      obtain rfl := List.mem_singleton.mp m
      refine ⟨by decide +kernel, ?_, show (0 : Rat) = ForYou.Numerics.val 0 by decide +kernel⟩
      simp only [openScore, Post.clear, video, Option.getD_some, Machine.f64]
      decide +kernel
    · rw [l]
      intro a m b m' _ _
      obtain rfl := List.mem_singleton.mp m
      obtain rfl := List.mem_singleton.mp m'
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨_, select_source (laws_met pow 9 _) cs s ?_ (by rw [c]; exact (by decide : 1 < 9)), ?_, ?_,
    pick_delivery r⟩
  · rw [c]
    intro a m
    obtain rfl := List.mem_singleton.mp m
    exact score_nan pow _ fun x e => by cases e; decide +kernel
  · change (pick (Machine.f64 pow) _ _ cs).1.map _ = _
    simp only [pick, pickFrom, l]
    rw [ordered, c]
    simp [descending, extras, ranking, eligible, allowed, carouselVideo, seen, video, withCarousel,
      Request.carousel, Post.clear, Post.mark, limit]
  · change (pick (Machine.f64 pow) _ _ cs).2.map _ = _
    simp only [pick, pickFrom, l]
    rfl

/-- On binary64, with `f64::is_finite`, for the context above. -/
theorem blending_1_false64 (pow : Float → Float → Float) : ¬Blending1 Float.isFinite (simple pow 2) {} :=
  (blending_1_false (laws_met pow 2 {}) Float.isFinite 1 1000 (by decide +kernel) (by decide +kernel)
    (show (1 : Float).isNaN = false by decide +kernel) (score_nan pow { tweet_id := 1 } (by simp))
    (show 1 < 2 by decide)).1

/-- A reading in which every post is `XFilters.followedOriginal`, apart from the fields that selection uses. -/
def demoReading (pow : Float → Float → Float) : Reading (Machine.f64 pow) :=
  reading64 pow (fun _ => XFilters.followedOriginal) (fun _ => rfl) fun _ => rfl

/-- The hypotheses of `select_response` hold for a request with one scored post, and it is in the response. -/
theorem composition_met (pow : Float → Float → Float) (s : Env Float) :
    let cs : List (Post Float) := [{ tweet_id := 100, score := .some 2 }]
    let p := filterQuery XFilters.demo ({} : Request Float)
    let V := FilterComposition.silent
    Ids ({} : Request Float) cs ∧
    FilterComposition.scoreAll V FilterComposition.phoenixScorers p
      (XFilters.survivors XFilters.phoenixPre p (cs.map (demoReading pow).view)) = cs.map (demoReading pow).view ∧
    (simple pow 2).select (args {} cs) s = .ok (picked (cs, [])) s ∧
    (FilterComposition.scoredPosts V p (cs.map (demoReading pow).view)).map (·.id) = [100] := by
  intro cs p V
  have v : (demoReading pow).view = (demoReading fun a _ => a).view := rfl
  rw [v]
  refine ⟨⟨?_, by simp⟩, by decide +kernel, ?_, by decide +kernel⟩
  · intro c m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by decide, by simp⟩
  · have l : (contenders {} cs).length < (simple pow 2).sel.fuel :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) (show 1 < 2 by decide)
    rw [select_source (laws_met pow 2 _) _ s ?_ l]
    · simp [cs, pick, pickFrom, ordered, contenders, descending, leftOver, extras, carouselOnly, Request.carousel,
        limit]
    · intro c m
      obtain rfl := List.mem_singleton.mp (List.mem_filter.mp m).1
      exact score_nan pow _ fun x e => by cases e; decide +kernel

end TopKSelection
