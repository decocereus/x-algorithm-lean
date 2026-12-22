import FieldProof.Fresh
import NetworkProof.Path

/-!
What both query stages of a pipeline leave in a field, and so what a hydrator that is off or returned an `Err` leaves.

The answer is **the value before the stage**. It is a default only where the query was `Fresh` and no other hydrator wrote the field.
-/
namespace FieldProof
open ServerProof HandlerProof NetworkProof WiringProof
open ForYou
variable {X C K : Type} {W : Works (Query X) C} {w : Wiring}

/-- What `k` returned in the pipeline `w`. A dependent hydrator reads the query after the first stage, all others the query of the pipeline. -/
def said (W : Works (Query X) C) (w : Wiring) (k : Built) (q : Query X) : Option (Query X) :=
  answer W k (if k ∈ w.dependent then stage W w.query q else q)

/-- No hydrator is in both stages, and none is there twice. -/
theorem stages_apart : ∀ w ∈ pipelines, (w.query ++ w.dependent).Nodup := by decide +kernel

theorem said_first (m : w ∈ pipelines) {k : Built} (hk : k ∈ w.query) (q : Query X) : said W w k q = answer W k q := by
  have := (List.nodup_append.mp (stages_apart w m)).2.2 k hk
  unfold said; rw [ite_eq_right fun h => this k h rfl]

theorem said_second {k : Built} (hk : k ∈ w.dependent) (q : Query X) : said W w k q = answer W k (stage W w.query q) := by
  unfold said; rw [ite_eq_left hk]

theorem in_first {k : Built} (hk : k ∈ w.query) : k ∈ w.query ++ w.dependent := List.mem_append_left _ hk
theorem in_second {k : Built} (hk : k ∈ w.dependent) : k ∈ w.query ++ w.dependent := List.mem_append_right _ hk

/-- **A field stays as it was if no hydrator that writes it gave an `Ok`.** `W` is any pipeline with the published `update`s: the hydrators may be off
or fail for any reason, and the others may return anything. -/
theorem unanswered_stays (f : Follows W w) (m : w ∈ pipelines) {q : Query X} {p : Path} (hp : p ∈ leaves)
    (failed : ∀ k ∈ w.query ++ w.dependent, p ∈ fields k.type → said W w k q = none) : get p ((W.pipeline w).query q) = get p q := by
  have quiet : ∀ k ∈ w.query ++ w.dependent, how k.type p = none ∨ said W w k q = none := fun k hk => by
    by_cases h : p ∈ fields k.type
    · exact .inr (failed k hk h)
    · exact .inl (how_none h)
  rw [pipeline_query, stage_quiet f m (fun _ => in_second) hp fun k hk => ?_, stage_quiet f m (fun _ => in_first) hp fun k hk => ?_]
  · rw [← said_first m hk]; exact quiet k (in_first hk)
  · rw [← said_second hk]; exact quiet k (in_second hk)

/-- **A hydrator writes no other field.** If `p` is in the text of no `update` of the pipeline, both stages keep it. -/
theorem unwritten_stays (f : Follows W w) (m : w ∈ pipelines) (q : Query X) {p : Path} (hp : p ∈ leaves)
    (nobody : ∀ k ∈ w.query ++ w.dependent, p ∉ fields k.type) : get p ((W.pipeline w).query q) = get p q :=
  unanswered_stays f m hp fun k hk h => absurd h (nobody k hk)

/-- `k` is the only hydrator of `w` that writes `p`. -/
def Alone (w : Wiring) (k : Built) (p : Path) : Prop :=
  k ∈ w.query ++ w.dependent ∧ p ∈ fields k.type ∧ ∀ k' ∈ w.query ++ w.dependent, p ∈ fields k'.type → k' = k

instance (w : Wiring) (k : Built) (p : Path) : Decidable (Alone w k p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **A field with one writer**: what the writer returned, merged in the way of its text, or else the value before. -/
theorem alone_value (f : Follows W w) (m : w ∈ pipelines) {k : Built} {p : Path} (hp : p ∈ leaves) (a : Alone w k p) (q : Query X) :
    get p ((W.pipeline w).query q) = (said W w k q).elim (get p q) fun r => merged (how k.type p) (get p q) (get p r) := by
  obtain ⟨hk, -, only⟩ := a
  have only' : ∀ k' ∈ w.query ++ w.dependent, how k'.type p ≠ none → k' = k := fun k' hk' n => by
    by_cases h : p ∈ fields k'.type
    · exact only k' hk' h
    · exact absurd (how_none h) n
  have apart := List.nodup_append.mp (stages_apart w m)
  rw [pipeline_query]
  rcases List.mem_append.mp hk with h | h
  · rw [stage_quiet f m (fun _ => in_second) hp fun k' hk' => ?_,
      stage_single f m (fun _ => in_first) apart.1 h hp (fun k' hk' => only' k' (in_first hk')), said_first m h]
    cases e : how k'.type p with
    | none => exact .inl rfl
    | some x => exact absurd (only' k' (in_second hk') (by rw [e]; exact nofun)).symm (apart.2.2 k h k' hk')
  · rw [stage_single f m (fun _ => in_second) apart.2.1 h hp (fun k' hk' => only' k' (in_second hk')), said_second h,
      stage_quiet f m (fun _ => in_first) hp fun k' hk' => ?_]
    cases e : how k'.type p with
    | none => exact .inl rfl
    | some x => exact absurd (only' k' (in_first hk') (by rw [e]; exact nofun)) (apart.2.2 k' hk' k h)

/-- **Every field that a hydrator writes is its alone**, but for the two in `shared_fields`. -/
theorem alone_but_two : ∀ w ∈ pipelines, ∀ k ∈ w.query ++ w.dependent, ∀ p ∈ fields k.type,
    p ≠ ["video_carousel_eligible"] → p ≠ ["video_carousel_hidden"] → Alone w k p := by decide +kernel

/-- **`video_carousel_eligible` in For You.** Both writers count: the second one can only switch it on. -/
theorem eligible_value (f : Follows W forYou) {k₁ k₂ : Built} (h₁ : k₁ ∈ forYou.query) (t₁ : k₁.type = "ServedHistoryQueryHydrator")
    (h₂ : k₂ ∈ forYou.dependent) (t₂ : k₂.type = "VideoCarouselTapperQueryHydrator") (q : Query X) :
    let p := ["video_carousel_eligible"]
    let first := (said W forYou k₁ q).elim (get p q) (get p)
    get p ((W.pipeline forYou).query q) = (said W forYou k₂ q).elim first fun r => first.or (get p r) := by
  intro p first
  have m : forYou ∈ pipelines := by decide +kernel
  have apart := List.nodup_append.mp (stages_apart forYou m)
  have a₁ : ∀ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" → ∀ k' ∈ forYou.query, how k'.type p ≠ none → k' = k := by decide +kernel
  have a₂ : ∀ k ∈ forYou.dependent, k.type = "VideoCarouselTapperQueryHydrator" → ∀ k' ∈ forYou.dependent, how k'.type p ≠ none → k' = k := by
    decide +kernel
  rw [pipeline_query, stage_single f m (fun _ => in_second) apart.2.1 h₂ (by decide +kernel) (a₂ k₂ h₂ t₂), ← said_second h₂,
    stage_single f m (fun _ => in_first) apart.1 h₁ (by decide +kernel) (a₁ k₁ h₁ t₁), ← said_first m h₁, t₁, t₂,
    show how "VideoCarouselTapperQueryHydrator" p = some .or from by decide +kernel,
    show how "ServedHistoryQueryHydrator" p = some .copy from by decide +kernel]
  rfl

/-- **`video_carousel_hidden` in Phoenix.** On if it was on or one of the three that answered says so. `b` is what each says. So one that fails leaves
what the other two say, and not a default. -/
theorem hidden_value (f : Follows W phoenix) {q : Query X} {b : Bool} (start : get ["video_carousel_hidden"] q = .bool b) (on : Built → Bool)
    (typed : ∀ k ∈ phoenix.query, ∀ r, ["video_carousel_hidden"] ∈ fields k.type → answer W k q = some r → get ["video_carousel_hidden"] r = .bool (on k)) :
    get ["video_carousel_hidden"] ((W.pipeline phoenix).query q) = .bool (b || (phoenix.query.filter fun k => (fields k.type).contains ["video_carousel_hidden"]).any
      fun k => (answer W k q).isSome && on k) := by
  have m : phoenix ∈ pipelines := by decide +kernel
  rw [pipeline_query, stage_quiet f m (fun _ => in_second) (by decide +kernel) fun k hk => .inl ?_,
    stage_or f m (fun _ => in_first) (by decide +kernel) (by decide +kernel) start on fun k hk o r a => typed k hk r ?_ a, List.any_filter]
  · have : ∀ k ∈ phoenix.query, (how k.type ["video_carousel_hidden"] == some .or) = (fields k.type).contains ["video_carousel_hidden"] := by decide +kernel
    refine congrArg (fun x => V.bool (b || x)) ?_
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [this k hk, Bool.and_assoc]
  · apply Classical.byContradiction; intro h; rw [how_none h] at o; cases o
  · exact (by decide +kernel : ∀ k ∈ phoenix.dependent, how k.type ["video_carousel_hidden"] = none) k hk

/-! ## Defaults -/

/-- **A failure leaves the default in a pipeline that a method calls**, for all twelve methods, if no other writer of the field answered. The one
exception is `served_ids`, where the list of the client stays. -/
theorem failure_leaves (T : Servers X K) {e : Entry.Endpoint} {o : X} {a : Ask} {h : History X K} {q : Query X} (is : T.sent e o a h = some q)
    (f : Follows W (wiringOf (pipeOf e))) : ∃ r, asked e a = some r ∧ ∀ p ∈ written,
      (∀ k ∈ (wiringOf (pipeOf e)).query ++ (wiringOf (pipeOf e)).dependent, p ∈ fields k.type → said W (wiringOf (pipeOf e)) k q = none) →
      get p ((W.pipeline (wiringOf (pipeOf e))).query q) = if p = ["served_ids"] then enc r.servedIds else dflt p := by
  obtain ⟨r, ask, fresh⟩ := received_fresh T is
  refine ⟨r, ask, fun p hp failed => ?_⟩
  rw [unanswered_stays f (by cases pipeOf e <;> decide +kernel) (List.mem_filter.mp hp).1 failed]
  split
  · next h => rw [h]; exact fresh.served
  · next h => exact fresh.rest p hp h

end FieldProof
