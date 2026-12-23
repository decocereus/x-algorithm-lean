import FiveProof.Results
import LateSelectionProof.Wired
import SelectorOrder
import Hydration

/-!
From the selection to the response, on one request.

`FiveProof.in_request` says what the selection is. After it, hydrators write to the posts, the five late filters run, and the pipeline cuts to 35. Here the
two halves meet: the filters read the same request as `select`, and what they get are the selected posts after the hydrators.
-/
namespace LateSelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open TopKProof (Request)
open FiveProof (Whole Outer Fits Passed Selected wanted whole Components History Run Arrives queryFields chosen rivals rest copies)
open AttachProof (Dials RankSetting)
open WiringProof (Built Within phoenix)
variable {F : Type}

/-! ## What the late hydrators must leave alone -/

/-- The fields of a post that this file follows through the late hydrators. -/
def kept4 : List String := ["tweet_id", "retweeted_tweet_id", "score", "video_carousel_extra"]
def keyOf (v : Val F) : List (Option (Val F)) := kept4.map (fieldV · v)

/-- Those fields as values. -/
structure Brief (F : Type) where
  id : Nat
  repost : Option Nat
  score : Option F
  extra : Bool
def Late.brief (p : Late F) : Brief F := ⟨p.facts.tweet_id, p.facts.retweeted_tweet_id, p.facts.score, p.facts.extra⟩
def Whole.brief (w : Whole F) : Brief F := ⟨w.post.id, w.post.post.retweeted_tweet_id, w.post.score, w.more.extra⟩
def Brief.key (b : Brief F) : List (Option (Val F)) := [some (u64 b.id), some (optV u64 b.repost), some (optV .flt b.score), some (.bool b.extra)]

theorem optV_inj {α : Type} {e : α → Val F} (h : ∀ a b, e a = e b → a = b) {x y : Option α} (g : optV e x = optV e y) : x = y := by
  cases x <;> cases y
  · rfl
  · cases g
  · cases g
  · injection g with g; exact congrArg some (h _ _ g)
theorem u64_inj {a b : Nat} (h : (u64 a : Val F) = u64 b) : a = b := by injection h with _ h; exact Int.ofNat.inj h
theorem Brief.key_inj {a b : Brief F} (h : a.key = b.key) : a = b := by
  obtain ⟨i, r, s, e⟩ := a
  obtain ⟨i', r', s', e'⟩ := b
  simp only [Brief.key, List.cons.injEq, Option.some.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases u64_inj h1
  cases optV_inj (fun _ _ => u64_inj) h2
  cases optV_inj (fun _ _ h => by injection h) h3
  injection h4 with h4
  cases h4
  rfl
theorem late_key (p : Late F) : keyOf p.enc = p.brief.key := by
  simp only [keyOf, kept4, List.map_cons, List.map_nil, Late.field, late_id, late_repost, late_score, late_extra]; rfl
theorem whole_key (w : Whole F) : keyOf w.enc = (Whole.brief w).key := by
  have e : ∀ f, fieldV f w.enc = assoc f (FiveProof.Whole.fields w) := fun _ => rfl
  simp only [keyOf, kept4, List.map_cons, List.map_nil, e]
  rw [show assoc "tweet_id" (FiveProof.Whole.fields w) = _ from whole.id_ w, show assoc "retweeted_tweet_id" (FiveProof.Whole.fields w) = _ from whole.repost_ w,
    show assoc "score" (FiveProof.Whole.fields w) = _ from whole.score_ w]
  have x : assoc "video_carousel_extra" (FiveProof.Whole.fields w) = some (.bool w.more.extra) := by
    simp [FiveProof.Whole.fields, AttachProof.Post.fields, AttachProof.Post.extra, FiveProof.More.fields, assoc]
  rw [x]; rfl

/-- If the hydrators leave the four fields alone, each late post is the selected post at the same place. -/
theorem same_briefs {hs : List (Late F)} {ws : List (Whole F)} (h : (hs.map Late.enc).map keyOf = (ws.map Whole.enc).map keyOf) :
    hs.map Late.brief = ws.map Whole.brief := by
  rw [List.map_map, List.map_map] at h
  refine (List.map_inj_right (f := Brief.key) fun _ _ => Brief.key_inj).mp ?_
  rw [List.map_map, List.map_map]
  refine Eq.trans ?_ (h.trans ?_)
  · exact List.map_congr_left fun p _ => (late_key p).symm
  · exact List.map_congr_left fun w _ => whole_key w

/-! ## Who can be in the response -/

section
variable {R : Rules F} {fm : FloatModel F} {final order : List (Whole F)} {carousel : Whole F → F} {hs : List (Late F)}
variable (h : hs.map Late.brief = (chosen whole R.request fm carousel order final).1.map Whole.brief)
include h

/-- **Only the first 50 places count.** Whatever the late filters leave is a post that `select` put at one of the first 50 places. The copies for the video carousel
are there only if the carousel is on, and then the last filter removes every one of them, because it asks the same request. -/
theorem from_first_fifty {p : Late F} (m : p ∈ (R.after fm hs).1) : ∃ w ∈ order.take 50, Whole.brief w = p.brief := by
  have st := ((who_stays R fm hs p).mp m).2
  have mb : p.brief ∈ hs.map Late.brief := List.mem_map_of_mem (stays_own m).1
  rw [h] at mb
  obtain ⟨w, mw, e⟩ := List.mem_map.mp mb
  rcases List.mem_append.mp mw with mw | mw
  · exact ⟨w, mw, e⟩
  · exfalso
    unfold copies at mw
    cases hc : R.request.carousel with
    | false => rw [hc] at mw; simp at mw
    | true =>
      rw [hc] at mw
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp mw
      have x : p.facts.extra = true := (congrArg Brief.extra e).symm
      simp [Rules.stays, hc, x] at st

/-- **A post after the 50th place never comes back**, however many posts the late filters remove. Its id is on no post of the response. -/
theorem fifty_first_out (distinct : (order.map Whole.id).Nodup) {i : Nat} (hi : 50 ≤ i) {w : Whole F} (at_ : order[i]? = some w) {p : Late F}
    (m : p ∈ R.result fm hs) : p.id ≠ w.id := by
  obtain ⟨u, mu, e⟩ := from_first_fifty h (List.mem_of_mem_take m)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mu
  rw [List.getElem?_take] at hj
  split at hj
  · rename_i lt
    intro same
    have ids : u.id = w.id := (congrArg Brief.id e).trans same
    obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
    have := (List.pairwise_iff_getElem.mp distinct) j i (by simpa using lj) (by simpa using li) (by omega)
    simp only [List.getElem_map, ei, ej] at this
    exact this ids
  · cases hj

/-- **A post for the carousel only is never in the response**, by its flag or by its sources, also if the carousel is off. It is not one of the rivals that get the
places, and the last filter removes the copies. The posts must have different ids. -/
theorem carousel_only_out (same : order.Perm (rivals whole R.request final)) (distinct : (final.map Whole.id).Nodup) {w : Whole F} (mw : w ∈ final)
    (alone : TopKProof.carouselOnly R.request (whole.post w) = true) {p : Late F} (m : p ∈ R.result fm hs) : p.id ≠ w.id := by
  obtain ⟨u, mu, e⟩ := from_first_fifty h (List.mem_of_mem_take m)
  have mr := List.mem_filter.mp (same.mem_iff.mp (List.mem_of_mem_take mu))
  have free : (!TopKProof.carouselOnly R.request (whole.post u)) = true := mr.2
  intro eq
  have ids : u.id = w.id := (congrArg Brief.id e).trans eq
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp mr.1
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp mw
  have apart := List.pairwise_iff_getElem.mp distinct
  have one : u = w := by
    rcases Nat.lt_trichotomy i j with l | l | l
    · have n := apart i j (by simpa using hi) (by simpa using hj) l
      simp only [List.getElem_map, ei, ej] at n
      exact absurd ids n
    · subst l; exact ei.symm.trans ej
    · have n := apart j i (by simpa using hj) (by simpa using hi) l
      simp only [List.getElem_map, ei, ej] at n
      exact absurd ids.symm n
  rw [one, alone] at free
  exact absurd free (by decide)

/-! ## The order -/

/-- Three facts about the numbers. `f64_lower` proves them for binary64. -/
structure Lower (fm : FloatModel F) : Prop where
  lt : ∀ x y, fm.le x y = true → fm.lt y x = false
  bottom : fm.le fm.negInf (fm.lit 0 1) = true

omit h in
/-- They hold for binary64, with both zeros and the infinities. -/
theorem f64_lower (pow : Float → Float → Float) : Lower (Machine.f64 pow) where
  lt x y h := by
    have h : x ≤ y := of_decide_eq_true h
    have nan : x.isNaN = false ∧ y.isNaN = false :=
      ⟨Bool.eq_false_iff.mpr fun e => (ForYou.Numerics.nan_unordered (.inl e)).2 h, Bool.eq_false_iff.mpr fun e => (ForYou.Numerics.nan_unordered (.inr e)).2 h⟩
    refine decide_eq_false fun l => ?_
    have a := (Machine.order_float nan.1 nan.2).2.mp h
    have b := (Machine.order_float nan.2 nan.1).1.mp l
    grind
  bottom := by
    show decide (-(1 / 0) ≤ Float.ofScientific 0 true 1) = true
    decide +kernel

/-- No score is below zero. A missing score is not. -/
def Floor (fm : FloatModel F) (x : Option F) : Prop := fm.lt (x.getD (fm.lit 0 1)) (fm.lit 0 1) = false

omit h in
theorem falls {fm : FloatModel F} (H : FloatLaws fm) (L : Lower fm) {x y : Option F} (d : fm.le (y.getD fm.negInf) (x.getD fm.negInf) = true)
    (ok : Floor fm x ∨ (x.isSome = true ∧ y.isSome = true)) : fm.lt (x.getD (fm.lit 0 1)) (y.getD (fm.lit 0 1)) = false := by
  cases x with
  | some x => cases y with
    | some y => exact L.lt _ _ d
    | none => rcases ok with ok | ok
              · exact ok
              · cases ok.2
  | none => cases y with
    | some y => exact L.lt _ _ (H.trans _ _ _ d L.bottom)
    | none => rcases ok with ok | ok
              · exact ok
              · cases ok.2

/-- What `select` guarantees about the order: a permutation of the rivals and, without a NaN, the order of the scores. -/
structure Ranked (fm : FloatModel F) (r : Request F) (final order : List (Whole F)) : Prop where
  perm : order.Perm (rivals whole r final)
  falls : order.Pairwise fun a b => fm.le (b.post.score.getD fm.negInf) (a.post.score.getD fm.negInf) = true
omit h in
theorem ranked {X : Outer F} {r : Request F} (H : FloatLaws X.fm) (o : Selected X r final order)
    (clean : ∀ c ∈ rivals whole r final, X.fm.nan (c.post.score.getD X.fm.negInf) = false) : Ranked X.fm r final order :=
  ⟨o.rivals, by rw [o.sorted clean]; exact (SelectorOrder.descending_stable H _ _ clean).ordered⟩

/-- **The kept posts, when no selected score is negative.** `S` are the posts at the first 50 places. The kept posts are those that the first four filters keep of `S`
alone, less those that the last filter takes from the feed. They are in the order of the selection, and each conversation keeps its first post that
the first three filters let through. The extras change nothing. Without extras it is enough that every selected post has a score. -/
theorem in_order (H : FloatLaws fm) (L : Lower fm) (o : Ranked fm R.request final order)
    (ok : (∀ w ∈ order.take 50, Floor fm w.post.score) ∨ (R.request.carousel = false ∧ ∀ w ∈ order.take 50, w.post.score.isSome = true)) :
    let S := hs.take (order.take 50).length
    S.map Late.brief = (order.take 50).map Whole.brief ∧ Falling fm S ∧
      (R.after fm hs).1 = (R.four fm S).1.filter (R.stays fm hs) ∧ (R.after fm hs).1.Sublist S ∧
      ∀ p, p ∈ (R.after fm hs).1 ↔ (S.filter R.own).find? (·.convo == p.convo) = some p ∧ R.stays fm hs p = true := by
  intro S
  have split : hs.map Late.brief = (order.take 50).map Whole.brief ++ (copies whole R.request fm carousel (rest whole R.request order final)).map Whole.brief := by
    rw [h, ← List.map_append]; rfl
  have front : S.map Late.brief = (order.take 50).map Whole.brief := by
    rw [List.map_take, split, ← List.length_map (f := Whole.brief), List.take_left]
  have back : (hs.drop (order.take 50).length).map Late.brief = (copies whole R.request fm carousel (rest whole R.request order final)).map Whole.brief := by
    rw [List.map_drop, split, ← List.length_map (f := Whole.brief), List.drop_left]
  have sort50 : ((order.take 50).map Whole.brief).Pairwise fun a b => fm.lt (a.score.getD (fm.lit 0 1)) (b.score.getD (fm.lit 0 1)) = false := by
    rw [List.pairwise_map]
    refine (o.falls.sublist (List.take_sublist 50 order)).imp_of_mem fun {a b} ma mb d => falls H L d ?_
    rcases ok with ok | ⟨-, ok⟩
    · exact .inl (ok a ma)
    · exact .inr ⟨ok a ma, ok b mb⟩
  have fall : Falling fm S := by rw [← front, List.pairwise_map] at sort50; exact sort50
  have cut : hs = S ++ hs.drop (order.take 50).length := (List.take_append_drop _ _).symm
  have alone : (R.after fm hs).1 = (R.four fm S).1.filter (R.stays fm hs) := by
    cases hc : R.request.carousel with
    | false =>
      have none_ : hs.drop (order.take 50).length = [] := by
        have : (hs.drop (order.take 50).length).map Late.brief = [] := by rw [back]; simp [copies, hc]
        exact List.map_eq_nil_iff.mp this
      rw [none_, List.append_nil] at cut
      rw [← cut, carousel_off hc, List.filter_eq_self.mpr]
      intro p _; simp [Rules.stays, hc]
    | true =>
      have ok : ∀ w ∈ order.take 50, Floor fm w.post.score := by
        rcases ok with ok | ⟨ok, -⟩
        · exact ok
        · rw [hc] at ok; cases ok
      have extras : ∀ e ∈ hs.drop (order.take 50).length, ∃ u ∈ rest whole R.request order final, e.brief = Whole.brief (whole.mark u) := by
        intro e m
        have m : e.brief ∈ _ := back ▸ List.mem_map_of_mem m
        obtain ⟨w, mw, ew⟩ := List.mem_map.mp m
        unfold copies at mw
        rw [hc] at mw
        obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mw
        exact ⟨u, (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take mu))).1, ew.symm⟩
      have low : ∀ p ∈ S, ∀ e ∈ hs.drop (order.take 50).length, fm.lt (p.scoreIn fm) (e.scoreIn fm) = false := by
        intro p mp e me_
        have mp : p.brief ∈ _ := front ▸ List.mem_map_of_mem mp
        obtain ⟨w, mw, ew⟩ := List.mem_map.mp mp
        obtain ⟨u, mu, eu⟩ := extras e me_
        have s1 : p.facts.score = w.post.score := (congrArg Brief.score ew).symm
        have s2 : e.facts.score = u.post.score := congrArg Brief.score eu
        unfold Late.scoreIn
        rw [s1, s2]
        rcases List.mem_append.mp mu with mu | mu
        · refine falls H L ?_ (.inl (ok w mw))
          have d := o.falls
          rw [← List.take_append_drop 50 order] at d
          exact (List.pairwise_append.mp d).2.2 w mw u mu
        · obtain ⟨v, -, rfl⟩ := List.mem_map.mp mu
          exact ok w mw
      have x := extras_harmless hc fm S _ (fun e m => by obtain ⟨u, -, eu⟩ := extras e m; exact congrArg Brief.extra eu) low
      rwa [← cut] at x
  obtain ⟨sub, find⟩ := dedup_falling (List.Pairwise.sublist List.filter_sublist fall : Falling fm (S.filter R.own))
  refine ⟨front, fall, alone, ?_, fun p => ?_⟩
  · rw [alone, four_kept]; exact List.filter_sublist.trans (sub.trans List.filter_sublist)
  · rw [alone, four_kept, List.mem_filter, mem_dedup, find]
end

/-! ## The published hydrators -/

section
open HydrationProof.Fields HydrationProof.Published

/-- The twelve hydrators after the selection, in the order of the constructor, each with the parsed function that writes to a post. -/
def lateWriters : List (String × Rs × Option (List String)) := [
  ("VFCandidateHydrator", vfUpdate, updateWrites vfUpdate), ("AdsBrandSafetyVfHydrator", adsBrandSafetyVfUpdate, updateWrites adsBrandSafetyVfUpdate),
  ("TweetTypeMetricsHydrator", tweetTypeMetricsUpdate, updateWrites tweetTypeMetricsUpdate),
  ("FollowingRepliedUsersHydrator", followingRepliedUsersUpdate, updateWrites followingRepliedUsersUpdate),
  ("MutualFollowJaccardHydrator", mutualFollowJaccardApply, applyWrites mutualFollowJaccardApply),
  ("TopicFeedbackContextHydrator", topicFeedbackContextApply, applyWrites topicFeedbackContextApply),
  ("AiTrendFeedbackContextHydrator", aiTrendFeedbackContextApply, applyWrites aiTrendFeedbackContextApply),
  ("VideoMediaHydrator", videoMediaApply, applyWrites videoMediaApply), ("VideoEmbeddingHydrator", videoEmbeddingApply, applyWrites videoEmbeddingApply),
  ("AncestorVideoHydrator", ancestorVideoUpdate, updateWrites ancestorVideoUpdate),
  ("ImmersiveAuthorEngagementCountsHydrator", immersiveAuthorEngagementCountsApply, applyWrites immersiveAuthorEngagementCountsApply),
  ("ImmersivePostEngagementCountsHydrator", immersivePostEngagementCountsApply, applyWrites immersivePostEngagementCountsApply)]

/-- What `select` and `DedupConversationFilter` go by. -/
def selectionFields : List String := kept4 ++ ["ancestors", "carousel_only", "retrieval_sources"]
/-- **These are the published ones, and none of them writes a field that decides about the selection.** The kernel reads the constructor and the texts. -/
theorem late_writers_spare : lateWriters.map (·.1) = phoenix.post.map (·.type) ∧ lateWriters.all (fun x => Hydration.spares selectionFields x.2.2) = true := by
  decide +kernel

/-- A post as a record. -/
def recordOf (v : Val F) : Rec (Option (Val F)) := (fieldV · v)
/-- The hydrator writes to posts only as its text may. What it writes is arbitrary. -/
def Does {Q : Type} (f : Rs) : Hydration.Part Q (Val F) → Prop
  | .one h => ∀ c x, UpdateMay f (recordOf c) (recordOf (h.update c x))
  | .two h => ∀ q cs v, ApplyMay f (cs.map recordOf) ((h.apply q cs v).map recordOf)

/-- The fields that the text may write to. -/
def writesOf {Q : Type} (f : Rs) : Hydration.Part Q (Val F) → Option (List String)
  | .one _ => updateWrites f
  | .two _ => applyWrites f
theorem does_keeps {Q : Type} {p : Hydration.Part Q (Val F)} {f : Rs} (d : Does f p) (h : Hydration.spares selectionFields (writesOf f p) = true) :
    p.Keeps keyOf := by
  have sub : ∀ x ∈ kept4, x ∈ selectionFields := fun x m => List.mem_append_left _ m
  cases p with
  | one p =>
    intro c x
    obtain ⟨ws, e, no⟩ := Hydration.spares_some h
    exact List.map_congr_left fun f m => update_frame e (d c x) f (no f (sub f m))
  | two p =>
    intro q cs v
    obtain ⟨ws, e, no⟩ := Hydration.spares_some h
    obtain ⟨l, same⟩ := apply_frame e (d q cs v)
    simp only [List.length_map] at l
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    rw [List.getElem_map, List.getElem_map]
    refine List.map_congr_left fun f m => ?_
    exact same i _ _ (by rw [List.getElem?_map, List.getElem?_eq_getElem h2]; rfl) (by rw [List.getElem?_map, List.getElem?_eq_getElem h1]; rfl) f (no f (sub f m))

/-- Each late hydrator that is on writes as the text of its type may. -/
def Published {Q : Type} (on : Built → Bool) (part : Built → Hydration.Part Q (Val F)) : Prop := ∀ k ∈ phoenix.post, on k = true → ∃ f, (k.type, f, writesOf f (part k)) ∈ lateWriters ∧ Does f (part k)
theorem published_keeps {Q : Type} {on : Built → Bool} {part : Built → Hydration.Part Q (Val F)} (p : Published on part) :
    ∀ k ∈ phoenix.post, on k = true → (part k).Keeps keyOf := by
  intro k m o
  obtain ⟨f, i, d⟩ := p k m o
  exact does_keeps d (List.all_eq_true.mp late_writers_spare.2 _ i)
end

/-! ## The whole request -/

/-- **From one request to its response.** This extends `FiveProof.in_request` to the end. `done` is a finished run of the parsed `execute_stages` with the
components that the parsed constructor lists. The five scorers, the selector and the five late filters are their parsed texts. All others are
arbitrary, except that the late hydrators write only where their texts may (`Published`).

The hydrators made one request `q₂`. The scorers, `select` and all five filters read it. `sel` is what `select` returned. `hs` are its posts after the late hydrators, with
the facts that these wrote. If the posts and the request have the types of their declarations, then the response has the first 35 posts that the five filters
leave (`Rules.result`), and `hs` are the selected posts at the same places. -/
theorem in_request {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {P : Picker F} {meters : History F → Meters F} {L : Components F}
    {on : Built → AttachProof.Query F → Bool} {G : StageProof.Fetches (AttachProof.Query F) (Val F) Built}
    {query : History F → Built → HydrationProof.QueryComp (AttachProof.Query F)} {part : History F → Built → Hydration.Part (AttachProof.Query F) (Val F)}
    {sched : History F → HydrationProof.Sched (AttachProof.Query F) (Val F)} {dropped : History F → Bool} {flag : String → AttachProof.Query F → Bool}
    {q₀ : AttachProof.Query F} {h t : History F} {v : StageProof.Val (AttachProof.Query F) (Val F) Built} {outs : List (StageProof.Val (AttachProof.Query F) (Val F) Built)}
    (o : WiringProof.Conditioned on (X.live b past (lateLeaves X.fm P meters L)) G query part) (selects : ∀ q, on phoenix.selector q = true)
    (sorts : (phoenix.crew query part sched dropped).Sorts) (texts : ∀ h q, Published (on · q) (part h))
    (done : StageProof.run (RunnerProof.composed (phoenix.leaves flag (X.live b past (lateLeaves X.fm P meters L))) (phoenix.fetches G) (phoenix.crew query part sched dropped))
      StageProof.Src.executeStages [.self, .query q₀] h = .ok (v, outs) t) :
    ∃ q₂ kept, Arrives on (X.live b past (lateLeaves X.fm P meters L)) G query part q₀ h t q₂ kept ∧
      ∀ (ws : List (Whole F)) k l ids carousel s kn sw, kept = ws.map Whole.enc → Fits X q₂ k l ids carousel ws.length → RankSetting X.A q₂ (ws.map Whole.full) s kn →
        assoc "EnableRanking" q₂.req.base.params = some (.bool sw) → (∀ w ∈ ws, w.post.marks.attached = none) →
        ∃ first second third final order, Passed X q₂ k l s sw ws first second third final ∧ Selected X (wanted q₂ k l ids) final order ∧
          let sel := chosen whole (wanted q₂ k l ids) X.fm carousel order final
          ∃ m post, m <+: t ∧ post = Delivery.runHydrators ((phoenix.post.filter (on · q₂)).map fun k => (part (h ++ m) k).comp.toDelivery) q₂ (sel.1.map Whole.enc) ∧
            ∀ (hs : List (Late F)) noVideos tune cell pick, post = hs.map Late.enc →
              Asks (queryFields q₂) q₂.req.base.params (wanted q₂ k l ids) noVideos tune cell → Picks P (queryFields q₂) tune pick →
              let R := rules P (queryFields q₂) (wanted q₂ k l ids) noVideos tune pick
              hs.map Late.brief = sel.1.map Whole.brief ∧ ∃ retrieved filtered, v = StageProof.ResponseV {
                query := q₂, retrieved, filtered, selected := (R.result X.fm hs).map Late.enc,
                nonSelected := sel.2.map Whole.enc ++ ((R.after X.fm hs).1.drop 35).map Late.enc } := by
  obtain ⟨q₂, kept, scored, sel, ar, -, -, up, m, post, g, filtered, retrieved, m1, m2, after, e⟩ := FiveProof.in_request o selects sorts done
  refine ⟨q₂, kept, ar, fun ws k l ids carousel s kn sw hk S R hs new => ?_⟩
  obtain ⟨first, second, third, final, order, pass, -, chose, eq⟩ := up ws k l ids carousel s kn sw hk S R hs new
  refine ⟨first, second, third, final, order, pass, chose, m, post, m1, by rw [m2, eq], ?_⟩
  intro hs noVideos tune cell pick hp a p rl
  have keep : post.map keyOf = ((chosen whole (wanted q₂ k l ids) X.fm carousel order final).1.map Whole.enc).map keyOf := by
    rw [m2, eq]
    refine Delivery.runHydrators_keys keyOf _ _ _ fun d md q cs v => ?_
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp md
    cases v with
    | none => rfl
    | some v => exact (published_keeps (texts _ q₂) k (List.mem_filter.mp mk).1 (List.mem_filter.mp mk).2).apply q cs v
  have len : post.length < 2 ^ 64 := by
    have n := congrArg List.length keep
    simp only [List.length_map, chosen, List.length_append, List.length_take] at n
    have c : (copies whole (wanted q₂ k l ids) X.fm carousel (rest whole (wanted q₂ k l ids) order final)).length ≤ (rest whole (wanted q₂ k l ids) order final).length := by
      unfold copies
      split
      · rw [List.length_map, List.length_take, List.length_mergeSort]
        exact Nat.le_trans (Nat.min_le_right _ _) (List.length_filter_le _ _)
      · exact Nat.zero_le _
    have restLen : (rest whole (wanted q₂ k l ids) order final).length =
        order.length - 50 + (final.filter fun c => TopKProof.carouselOnly (wanted q₂ k l ids) (whole.post c)).length := by simp [rest, TopKProof.limit]
    have r := chose.rivals.length_eq
    have both := (List.filter_append_perm (fun c => TopKProof.carouselOnly (wanted q₂ k l ids) (whole.post c)) final).length_eq
    simp only [rivals, List.length_append] at r both
    generalize (copies whole (wanted q₂ k l ids) X.fm carousel (rest whole (wanted q₂ k l ids) order final)).length = extras at c n
    simp only [TopKProof.limit] at n
    have w := pass.posts_stay.1
    have w := congrArg List.length w
    simp only [List.length_map] at w
    have z := S.size
    omega
  rw [hp] at after len
  have done := runner_late o.filterOn a p hs (by simpa using len) after
  refine ⟨same_briefs (by rw [← hp]; exact keep), retrieved, filtered, ?_⟩
  rw [e, done, eq]
  simp only [both, Rules.result, List.map_take, List.map_drop]
  rfl
end LateSelectionProof
