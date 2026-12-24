import VisibilityWritesProof.Published

/-!
# When the evaluator gives a result

`applyText` leaves the posts as they were if `runApply` gives none. That would make `Follows` true for no good reason if it happened on every input. Here it is excluded for each of the
seven texts: **for any posts that have the fields that the text writes, and any fetched value of the shape that its Rust type gives, `runApply` has a result.** The lists may have any
length, and any keys may be missing from a map.

What a result holds is in `text_may` for the fields that must stay, and in `Example.lean` for examples of the new values.
-/
namespace VisibilityWrites
open TimelineProof (Val Env assoc put mapGet)
open Bridge (Rs)
open FilterMissing (put_assoc)
open HydrationProof.Published
set_option autoImplicit false

/-- The value has these fields. -/
def Has (fs : List String) (v : Val) : Prop := ∃ n xs, v = .struct n xs ∧ ∀ f ∈ fs, ∃ x, assoc f xs = some x

/-- The value is an `Option` of something that is `P`. -/
def Optional (P : Val → Prop) (v : Val) : Prop := v = .ctor "None" [] ∨ ∃ x, v = .ctor "Some" [x] ∧ P x

/-- The value of each entry is a pair. -/
def Pairs (es : List (Nat × Val)) : Prop := ∀ e ∈ es, ∃ a b, e.2 = .tup [a, b]

theorem get_pair {i : Nat} {es : List (Nat × Val)} : ∀ {v : Val}, Pairs es → mapGet i es = some v → ∃ a b, v = .tup [a, b] := by
  induction es with
  | nil =>
    intro v _ h
    exact lost (show (none : Option Val) = some v from h)
  | cons e es ih =>
    intro v p h
    obtain ⟨x, w⟩ := e
    have h' : (if x = i then some w else mapGet i es) = some v := h
    split at h'
    · rw [← Option.some.inj h']
      exact p (x, w) List.mem_cons_self
    · exact ih (fun e m => p e (List.mem_cons_of_mem _ m)) h'

theorem without_pairs {i : Nat} {es : List (Nat × Val)} (p : Pairs es) : Pairs (without i es) := fun e m => p e (List.mem_filter.mp m).1

/-! ## Rounds -/

/-- If each round has a result, the loop has one. `I` is what the other variables keep, `A` is about the posts and `B` about the items. -/
theorem rounds_defined {c : String} {p b : Rs} (I : Env → Prop) (A B : Val → Prop)
    (step : ∀ (s : Env) (v u : Val), I s → A v → B u → ∃ w s',
      (declare (hit p [u]) ((c, v) :: s)).bind (fun t => (exec b t).map (leave (s.length + 1))) = some ((c, w) :: s') ∧ I s') :
    ∀ (vs us : List Val) (s : Env), I s → (∀ v ∈ vs, A v) → (∀ u ∈ us, B u) → ∃ ws, rounds c p (exec b) vs us s = some ws := by
  intro vs
  induction vs with
  | nil => exact fun _ _ _ _ _ => ⟨[], rfl⟩
  | cons v vs ih =>
    intro us s i hv hu
    cases us with
    | nil => exact ⟨v :: vs, rfl⟩
    | cons u us =>
      obtain ⟨w, s', e, i'⟩ := step s v u i (hv v List.mem_cons_self) (hu u List.mem_cons_self)
      obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨t', ht', e⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨ws, h⟩ := ih us s' i' (fun x m => hv x (List.mem_cons_of_mem _ m)) (fun x m => hu x (List.mem_cons_of_mem _ m))
      refine ⟨w :: ws, ?_⟩
      show (declare (hit p [u]) ((c, v) :: s)).bind (fun t => (exec b t).bind fun t => onward (rounds c p (exec b) vs us) (leave (s.length + 1) t)) = some (w :: ws)
      rw [ht]
      show (exec b t).bind (fun t => onward (rounds c p (exec b) vs us) (leave (s.length + 1) t)) = some (w :: ws)
      rw [ht']
      show onward (rounds c p (exec b) vs us) (leave (s.length + 1) t') = some (w :: ws)
      rw [e]
      exact congrArg (fun o : Option (List Val) => o.map fun ws => w :: ws) h

theorem runs_zip {n a q cs z' c : String} {z t₁ t₂ t₃ t₄ r p it b e : Rs} {self query : Val} {us vs : List Val} (h1 : paramName z = some z')
    (h2 : header cs p it = some (c, e, some (.var z'))) :
    runApply (applyFn n a q cs z t₁ t₂ t₃ t₄ r p it b) self query (.list us) vs = rounds c e (exec b) vs us [(z', .list us), (q, query), (a, self)] := by
  show (paramName z).bind (fun z => over cs p it (exec b) vs [(z, .list us), (q, query), (a, self)]) = _
  rw [h1]
  show (header cs p it).bind (fun h => (items h.2.2 vs.length [(z', .list us), (q, query), (a, self)]).bind
    fun us' => rounds h.1 h.2.1 (exec b) vs us' [(z', .list us), (q, query), (a, self)]) = _
  rw [h2]
  have i : items (some (.var z')) vs.length [(z', .list us), (q, query), (a, self)] = some us := by simp [tl]
  show (items (some (.var z')) vs.length [(z', .list us), (q, query), (a, self)]).bind
    (fun us' => rounds c e (exec b) vs us' [(z', .list us), (q, query), (a, self)]) = _
  rw [i]
  rfl

theorem runs_count {n a q cs z' c : String} {z t₁ t₂ t₃ t₄ r p it b e : Rs} {self query fetched : Val} {vs : List Val} (h1 : paramName z = some z')
    (h2 : header cs p it = some (c, e, none)) :
    runApply (applyFn n a q cs z t₁ t₂ t₃ t₄ r p it b) self query fetched vs =
      rounds c e (exec b) vs ((List.range vs.length).map .nat) [(z', fetched), (q, query), (a, self)] := by
  show (paramName z).bind (fun z => over cs p it (exec b) vs [(z, fetched), (q, query), (a, self)]) = _
  rw [h1]
  show (header cs p it).bind (fun h => (items h.2.2 vs.length [(z', fetched), (q, query), (a, self)]).bind
    fun us' => rounds h.1 h.2.1 (exec b) vs us' [(z', fetched), (q, query), (a, self)]) = _
  rw [h2]
  rfl

/-- The body of the loop. -/
def loopBody : Rs → Rs
  | .fn _ _ _ (.blk (.cons (.forE _ _ b) .nil)) => b
  | _ => .nil

/-! ## Three texts: `if let Some(x) = x { candidate.f = x; }` -/

/-- The body `{ if let Some(x) = x { candidate.f = x; } }`. -/
def optionCopy (x f : String) : Rs :=
  .blk (.cons (.ite (.letc (.call (.path "Some") (.cons (.var x) .nil)) (.var x)) (.blk (.cons (.semi (.assign (.field (.var "candidate") f) (.var x))) .nil)) (.tup .nil)) .nil)

theorem option_step {x f : String} (hx : ¬ x = "candidate") (s : Env) (v u : Val) (_ : True) (hv : Has [f] v) (hu : Optional (fun _ => True) u) : ∃ w s',
    (declare (hit (.var x) [u]) (("candidate", v) :: s)).bind (fun t => (exec (optionCopy x f) t).map (leave (s.length + 1))) = some (("candidate", w) :: s') ∧ True := by
  obtain ⟨n, xs, rfl, h⟩ := hv
  obtain ⟨z, hz⟩ := h f List.mem_cons_self
  rcases hu with rfl | ⟨y, rfl, _⟩
  · exact ⟨.struct n xs, s, by simp [tl, optionCopy], trivial⟩
  · obtain ⟨gs, g, _, _⟩ := put_assoc f y z xs hz
    exact ⟨.struct n gs, s, by simp [tl, optionCopy, hx, g], trivial⟩

section
variable (self query : Val) {us vs : List Val}

/-- **`MutualFollowJaccardHydrator`**: a result for every list of `Option`s. -/
theorem mutualFollowJaccard_defined (hu : ∀ u ∈ us, Optional (fun _ => True) u) (hv : ∀ v ∈ vs, Has ["mutual_follow_jaccard"] v) :
    ∃ ws, runApply mutualFollowJaccardApply self query (.list us) vs = some ws := by
  have e : runApply mutualFollowJaccardApply self query (.list us) vs = rounds "candidate" (.var "jaccard") (exec (optionCopy "jaccard" "mutual_follow_jaccard")) vs us
      [("jaccards", .list us), ("_query", query), ("self", self)] := runs_zip (by rfl) (by decide +kernel)
  rw [e]
  exact rounds_defined (fun _ => True) _ _ (option_step (by decide)) vs us _ trivial hv hu

/-- **`ImmersiveAuthorEngagementCountsHydrator`** -/
theorem immersiveAuthor_defined (hu : ∀ u ∈ us, Optional (fun _ => True) u) (hv : ∀ v ∈ vs, Has ["immersive_author_engagement_counts"] v) :
    ∃ ws, runApply immersiveAuthorEngagementCountsApply self query (.list us) vs = some ws := by
  have e : runApply immersiveAuthorEngagementCountsApply self query (.list us) vs = rounds "candidate" (.var "counts")
      (exec (optionCopy "counts" "immersive_author_engagement_counts")) vs us [("fetched", .list us), ("_query", query), ("self", self)] := runs_zip (by rfl) (by decide +kernel)
  rw [e]
  exact rounds_defined (fun _ => True) _ _ (option_step (by decide)) vs us _ trivial hv hu

/-- **`ImmersivePostEngagementCountsHydrator`** -/
theorem immersivePost_defined (hu : ∀ u ∈ us, Optional (fun _ => True) u) (hv : ∀ v ∈ vs, Has ["immersive_post_counts"] v) :
    ∃ ws, runApply immersivePostEngagementCountsApply self query (.list us) vs = some ws := by
  have e : runApply immersivePostEngagementCountsApply self query (.list us) vs = rounds "candidate" (.var "counts")
      (exec (optionCopy "counts" "immersive_post_counts")) vs us [("fetched", .list us), ("_query", query), ("self", self)] := runs_zip (by rfl) (by decide +kernel)
  rw [e]
  exact rounds_defined (fun _ => True) _ _ (option_step (by decide)) vs us _ trivial hv hu

/-! ## The two video texts -/

theorem embedding_step (s : Env) (v u : Val) (_ : True) (hv : Has ["video_embedding"] v) (_ : True) : ∃ w s',
    (declare (hit (.var "embedding") [u]) (("candidate", v) :: s)).bind (fun t => (exec (loopBody videoEmbeddingApply) t).map (leave (s.length + 1))) =
      some (("candidate", w) :: s') ∧ True := by
  obtain ⟨n, xs, rfl, h⟩ := hv
  obtain ⟨z, hz⟩ := h "video_embedding" List.mem_cons_self
  obtain ⟨gs, g, _, _⟩ := put_assoc "video_embedding" u z xs hz
  exact ⟨.struct n gs, s, by simp [tl, loopBody, videoEmbeddingApply, g], trivial⟩

/-- **`VideoEmbeddingHydrator`**: a result for every list. -/
theorem videoEmbedding_defined (hv : ∀ v ∈ vs, Has ["video_embedding"] v) : ∃ ws, runApply videoEmbeddingApply self query (.list us) vs = some ws := by
  have e : runApply videoEmbeddingApply self query (.list us) vs = rounds "candidate" (.var "embedding") (exec (loopBody videoEmbeddingApply)) vs us
      [("embeddings", .list us), ("_query", query), ("self", self)] := runs_zip (by rfl) (by decide +kernel)
  rw [e]
  exact rounds_defined (fun _ => True) _ (fun _ => True) embedding_step vs us _ trivial hv fun _ _ => trivial

theorem media_step (s : Env) (v u : Val) (_ : True) (hv : Has ["video_aspect_ratio", "video_media_id", "video_md5_hashes"] v)
    (hu : Optional (Has ["aspect_ratio", "media_id", "md5_hashes"]) u) : ∃ w s',
    (declare (hit (.var "value") [u]) (("candidate", v) :: s)).bind (fun t => (exec (loopBody videoMediaApply) t).map (leave (s.length + 1))) =
      some (("candidate", w) :: s') ∧ True := by
  obtain ⟨n, xs, rfl, h⟩ := hv
  rcases hu with rfl | ⟨y, rfl, m, ys, rfl, k⟩
  · exact ⟨.struct n xs, s, by simp [tl, loopBody, videoMediaApply], trivial⟩
  · obtain ⟨a₁, k₁⟩ := k "aspect_ratio" (by simp)
    obtain ⟨a₂, k₂⟩ := k "media_id" (by simp)
    obtain ⟨a₃, k₃⟩ := k "md5_hashes" (by simp)
    obtain ⟨z₁, h₁⟩ := h "video_aspect_ratio" (by simp)
    obtain ⟨z₂, h₂⟩ := h "video_media_id" (by simp)
    obtain ⟨z₃, h₃⟩ := h "video_md5_hashes" (by simp)
    obtain ⟨g₁, p₁, _, o₁⟩ := put_assoc "video_aspect_ratio" a₁ z₁ xs h₁
    obtain ⟨g₂, p₂, _, o₂⟩ := put_assoc "video_media_id" a₂ z₂ g₁ ((o₁ "video_media_id" (by decide)).trans h₂)
    obtain ⟨g₃, p₃, _, _⟩ := put_assoc "video_md5_hashes" a₃ z₃ g₂ ((o₂ "video_md5_hashes" (by decide)).trans ((o₁ "video_md5_hashes" (by decide)).trans h₃))
    exact ⟨.struct n g₃, s, by simp [tl, loopBody, videoMediaApply, k₁, k₂, k₃, p₁, p₂, p₃], trivial⟩

/-- **`VideoMediaHydrator`**: a result for every list of `Option`s of a value with the three fields. -/
theorem videoMedia_defined (hu : ∀ u ∈ us, Optional (Has ["aspect_ratio", "media_id", "md5_hashes"]) u)
    (hv : ∀ v ∈ vs, Has ["video_aspect_ratio", "video_media_id", "video_md5_hashes"] v) : ∃ ws, runApply videoMediaApply self query (.list us) vs = some ws := by
  have e : runApply videoMediaApply self query (.list us) vs = rounds "candidate" (.var "value") (exec (loopBody videoMediaApply)) vs us
      [("values", .list us), ("_query", query), ("self", self)] := runs_zip (by rfl) (by decide +kernel)
  rw [e]
  exact rounds_defined (fun _ => True) _ _ media_step vs us _ trivial hv hu

/-! ## The two texts that take entries out of a map -/

/-- Two writes to different fields work. -/
theorem put_two {f g : String} (ne : g ≠ f) {xs : List (String × Val)} {x y : Val} (hf : assoc f xs = some x) (hg : assoc g xs = some y) (a b : Val) :
    ∃ ys zs, put f a xs = some ys ∧ put g b ys = some zs ∧ ∀ j, j ≠ f → j ≠ g → assoc j zs = assoc j xs := by
  obtain ⟨ys, p₁, _, o₁⟩ := put_assoc f a x xs hf
  obtain ⟨zs, p₂, _, o₂⟩ := put_assoc g b y ys ((o₁ g ne).trans hg)
  exact ⟨ys, zs, p₁, p₂, fun j n m => (o₂ j m).trans (o₁ j n)⟩

theorem trend_step (s : Env) (v u : Val) (hs : ∃ es, s = [("trends", .map es), ("_query", query), ("self", self)] ∧ Pairs es)
    (hv : Has ["ai_trend_name", "ai_trend_id"] v) (hu : ∃ i, u = .nat i) : ∃ w s',
    (declare (hit (.var "i") [u]) (("candidate", v) :: s)).bind (fun t => (exec (loopBody aiTrendFeedbackContextApply) t).map (leave (s.length + 1))) =
      some (("candidate", w) :: s') ∧ ∃ es, s' = [("trends", .map es), ("_query", query), ("self", self)] ∧ Pairs es := by
  obtain ⟨es, rfl, pe⟩ := hs
  obtain ⟨n, xs, rfl, h⟩ := hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨z₁, h₁⟩ := h "ai_trend_name" (by simp)
  obtain ⟨z₂, h₂⟩ := h "ai_trend_id" (by simp)
  cases hm : mapGet i es with
  | none =>
    obtain ⟨ys, zs, p₁, p₂, _⟩ := put_two (by decide) h₁ h₂ (.ctor "None" []) (.ctor "None" [])
    exact ⟨.struct n zs, [("trends", .map (without i es)), ("_query", query), ("self", self)], by simp [tl, loopBody, aiTrendFeedbackContextApply, hm, p₁, p₂],
      without i es, rfl, without_pairs pe⟩
  | some e =>
    obtain ⟨a, b, rfl⟩ := get_pair pe hm
    obtain ⟨ys, zs, p₁, p₂, _⟩ := put_two (by decide) h₁ h₂ (.ctor "Some" [a]) (.ctor "Some" [b])
    exact ⟨.struct n zs, [("trends", .map (without i es)), ("_query", query), ("self", self)], by simp [tl, loopBody, aiTrendFeedbackContextApply, hm, p₁, p₂],
      without i es, rfl, without_pairs pe⟩

/-- **`AiTrendFeedbackContextHydrator`**: a result for every map to pairs. -/
theorem aiTrendFeedbackContext_defined {es : List (Nat × Val)} (he : Pairs es) (hv : ∀ v ∈ vs, Has ["ai_trend_name", "ai_trend_id"] v) :
    ∃ ws, runApply aiTrendFeedbackContextApply self query (.map es) vs = some ws := by
  have e : runApply aiTrendFeedbackContextApply self query (.map es) vs = rounds "candidate" (.var "i") (exec (loopBody aiTrendFeedbackContextApply)) vs
      ((List.range vs.length).map .nat) [("trends", .map es), ("_query", query), ("self", self)] := runs_count (by rfl) (by decide +kernel)
  rw [e]
  refine rounds_defined (fun s => ∃ es, s = [("trends", .map es), ("_query", query), ("self", self)] ∧ Pairs es) _ (fun u => ∃ i, u = .nat i) (trend_step self query) vs _ _
    ⟨es, rfl, he⟩ hv fun u m => ?_
  obtain ⟨i, _, h⟩ := List.mem_map.mp m
  exact ⟨i, h.symm⟩

/-- A `TopicFeedbackContext` with these two maps. -/
abbrev context (m : String) (es gs : List (Nat × Val)) : Val := .struct m [("feedback_topics", .map es), ("grok_topics", .map gs)]

theorem topic_step (s : Env) (v u : Val) (hs : ∃ m es gs, s = [("context", context m es gs), ("_query", query), ("self", self)] ∧ Pairs es)
    (hv : Has ["topic_feedback_topic", "topic_feedback_topic_id", "grok_topics"] v) (hu : ∃ i, u = .nat i) : ∃ w s',
    (declare (hit (.var "i") [u]) (("candidate", v) :: s)).bind (fun t => (exec (loopBody topicFeedbackContextApply) t).map (leave (s.length + 1))) =
      some (("candidate", w) :: s') ∧ ∃ m es gs, s' = [("context", context m es gs), ("_query", query), ("self", self)] ∧ Pairs es := by
  obtain ⟨m, es, gs, rfl, pe⟩ := hs
  obtain ⟨n, xs, rfl, h⟩ := hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨z₁, h₁⟩ := h "topic_feedback_topic" (by simp)
  obtain ⟨z₂, h₂⟩ := h "topic_feedback_topic_id" (by simp)
  obtain ⟨z₃, h₃⟩ := h "grok_topics" (by simp)
  cases hm : mapGet i es with
  | none =>
    obtain ⟨ys, zs, p₁, p₂, o⟩ := put_two (by decide) h₁ h₂ (.ctor "None" []) (.ctor "None" [])
    obtain ⟨rs, p₃, _, _⟩ := put_assoc "grok_topics" (found (mapGet i gs)) z₃ zs ((o "grok_topics" (by decide) (by decide)).trans h₃)
    exact ⟨.struct n rs, [("context", context m (without i es) (without i gs)), ("_query", query), ("self", self)],
      by simp [tl, loopBody, topicFeedbackContextApply, context, hm, p₁, p₂, p₃], m, without i es, without i gs, rfl, without_pairs pe⟩
  | some e =>
    obtain ⟨a, b, rfl⟩ := get_pair pe hm
    obtain ⟨ys, zs, p₁, p₂, o⟩ := put_two (by decide) h₁ h₂ (.ctor "Some" [a]) (.ctor "Some" [b])
    obtain ⟨rs, p₃, _, _⟩ := put_assoc "grok_topics" (found (mapGet i gs)) z₃ zs ((o "grok_topics" (by decide) (by decide)).trans h₃)
    exact ⟨.struct n rs, [("context", context m (without i es) (without i gs)), ("_query", query), ("self", self)],
      by simp [tl, loopBody, topicFeedbackContextApply, context, hm, p₁, p₂, p₃], m, without i es, without i gs, rfl, without_pairs pe⟩

/-- **`TopicFeedbackContextHydrator`**: a result for every context whose first map goes to pairs. -/
theorem topicFeedbackContext_defined {m : String} {es gs : List (Nat × Val)} (he : Pairs es)
    (hv : ∀ v ∈ vs, Has ["topic_feedback_topic", "topic_feedback_topic_id", "grok_topics"] v) :
    ∃ ws, runApply topicFeedbackContextApply self query (context m es gs) vs = some ws := by
  have e : runApply topicFeedbackContextApply self query (context m es gs) vs = rounds "candidate" (.var "i") (exec (loopBody topicFeedbackContextApply)) vs
      ((List.range vs.length).map .nat) [("context", context m es gs), ("_query", query), ("self", self)] := runs_count (by rfl) (by decide +kernel)
  rw [e]
  refine rounds_defined (fun s => ∃ m es gs, s = [("context", context m es gs), ("_query", query), ("self", self)] ∧ Pairs es) _ (fun u => ∃ i, u = .nat i)
    (topic_step self query) vs _ _ ⟨m, es, gs, rfl, he⟩ hv fun u m => ?_
  obtain ⟨i, _, h⟩ := List.mem_map.mp m
  exact ⟨i, h.symm⟩
end

end VisibilityWrites
