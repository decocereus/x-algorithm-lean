import Bridge.Filters2
import FieldProof.Nested
import FieldProof.Run

/-!
The served history from the lookup to the filter, on published text.

`FieldProof.Example` has stand-ins for the lookup and for the filter. Here both are the parsed text:

1. `served_runs` runs the `hydrate` of `ServedHistoryQueryHydrator` on every answer of its two lookups.
2. `served_lookup` puts that into a pipeline: what `served_ids` and two flags hold afterwards.
3. `served_decides` goes on through Phoenix to the parsed `filter` of `PreviouslyServedPostsFilter`, with both gates at the published defaults.

`recently_served_ids`, `is_module_eligible`, `other_platform_recent` and two functions that name the platform and the timeline are not in
the text of `hydrate`. They are inputs (`Helpers`). `recentIds` and `eligible` are models by hand of the first two, which `checks/QueryFields.py`
compares with compiled Rust. `hides_failure` is about an edited lookup, for which none of this holds.
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof
variable {X C D : Type}

/-! ## 1. The text -/

/-- `ServerProof.eval` has no `*`. This reads `a * b` as the call of a function with the name `*`, which `lookupWorld` answers. The arguments are still
evaluated from left to right. A `*` in any other place than these stays, and `eval` is then stuck. -/
def starCalls : Bridge.Rs → Bridge.Rs
  | .bin op a b => if op = "*" then .call (.var "*") (.cons a (.cons b .nil)) else .bin op a b
  | .cons a b => .cons (starCalls a) (starCalls b)
  | .blk a => .blk (starCalls a)
  | .letS p t i e => .letS p t (starCalls i) e
  | .call f as => .call f (starCalls as)
  | .fn n ps t b => .fn n ps t (starCalls b)
  | r => r

/-- What `hydrate` calls and what its switches say. -/
structure Helpers (X : Type) where
  /-- `app_id_to_served_history_id`. -/
  platform : Int → V X
  /-- `TimelineType::for_request`. -/
  timeline : V X → V X
  /-- `recently_served_ids(history, now_ms, duration_minutes, max_items)`. -/
  recent : List (V X) → Int → Nat → Nat → List Nat
  /-- `is_module_eligible(history, entity_type, fatigue_interval_ms, now_ms)`. -/
  eligible : List (V X) → String → Int → Int → Bool
  duration : Nat
  number : Nat
  followHours : Nat
  surveyMinutes : Nat
  carouselMinutes : Nat

def Helpers.switch (H : Helpers X) (n : String) : Option (V X) :=
  if n = "ExcludeServedTweetIdsDuration" then some (.nat H.duration) else if n = "ExcludeServedTweetIdsNumber" then some (.nat H.number)
  else if n = "WhoToFollowFatigueHours" then some (.nat H.followHours) else if n = "FeedSurveyFatigueMinutes" then some (.nat H.surveyMinutes)
  else if n = "VideoCarouselFatigueMinutes" then some (.nat H.carouselMinutes) else none

/-- The two lookups, and `Helpers`. `d` is `ScoredPostsQuery::default()`. -/
def lookupWorld (d : Query X) (H : Helpers X) (own others : Remote (V X)) : World X Unit where
  call _ := stuck
  remote c := if c.name = "get_recent" then some (pure own) else if c.name = "other_platform_recent" then some (pure others) else none
  pure v m as := match v, as with
    | .handle _, as => if m = "get_recent" then some (.fut v m as []) else none
    | .struct _ _, as => if m = "other_platform_recent" then some (.fut v m as []) else none
    | .ext _, [.tag t] => if m = "get" then H.switch t else none
    | .list a, [.list b] => if m = "chain" then some (.list (a ++ b)) else none
    | .unit, [.int i] => if m = "app_id_to_served_history_id" then some (H.platform i) else none
    | .unit, [.tag t] => if m = "TimelineType::for_request" then some (H.timeline (.tag t)) else none
    -- `i64`. The left side is a `u32` in the text, so the product is in range.
    | .unit, [.int a, .nat b] => if m = "*" then some (.int (a * b)) else none
    | .unit, [.list h, .tag t, .int ms, .int now] => if m = "is_module_eligible" then some (.bool (H.eligible h t ms now)) else none
    | .unit, [.list h, .int now, .nat min, .nat n] => if m = "recently_served_ids" then some (enc (H.recent h now min n)) else none
    | _, _ => none
  mutating _ _ _ := none
  default t := if t = "ScoredPostsQuery" then some (queryV d) else none
  const _ := none

/-- `hydrate` of `ServedHistoryQueryHydrator`. `own` answers `get_recent` and `others` answers `other_platform_recent`. -/
def lookedUp (d : Query X) (H : Helpers X) (own others : Remote (V X)) (q : Query X) : Out Unit Empty (V X × List (V X)) :=
  hydrated (lookupWorld d H own others) (starCalls Src.servedHistoryQueryHydrator) "client" q

/-- What it returns for the history `es` of this platform and `os` of the others. -/
def servedAnswer (d : Query X) (H : Helpers X) (es os : List (V X)) (q : Query X) : Query X := { d with
  servedIds := H.recent (es ++ os) q.requestTimeMs H.duration H.number
  hidden.servedHistory := .list es
  hidden.whoToFollowEligible := .bool (H.eligible es "EntityIdType::WHO_TO_FOLLOW" (wrap64 H.followHours * (3600000 : Nat)) q.requestTimeMs)
  hidden.feedSurveyEligible := .bool (H.eligible es "EntityIdType::ANNOTATION" (wrap64 H.surveyMinutes * (60000 : Nat)) q.requestTimeMs)
  hidden.videoCarouselEligible := .bool (H.eligible es "EntityIdType::VIDEO_CAROUSEL_MODULE" (wrap64 H.carouselMinutes * (60000 : Nat)) q.requestTimeMs) }

set_option maxRecDepth 100000 in
/-- **The published `hydrate` on every pair of answers.** An error of the lookup for this platform is an `Err`, whatever the other platforms gave. -/
theorem served_runs (d q : Query X) (H : Helpers X) (ms ms' : Nat) (late late' : Bool) (es os : List (V X)) (e : String) :
    let others := Remote.returns ms' late' (V.list os)
    lookedUp d H (.returns ms late (.ok (.list es))) others q = .ok (.ok (queryV (servedAnswer d H es os q)), []) [] ∧
    lookedUp d H (.returns ms late (.err (.str e))) others q = .ok (.err (.str e), []) [] ∧
    lookedUp d H (.panics ms late) others q = .panic [] ∧ lookedUp d H .hangs others q = .never [] ∧
    lookedUp d H (.returns ms late (.ok (.list es))) .hangs q = .never [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> computes

-- `entries` is `unwrap_or_default()` here, and `map_err(..)?` in the published text.
field_item Edited.forgivingLookup r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let platform = app_id_to_served_history_id(query.client_app_id);
        let timeline_type = TimelineType::for_request(query.request_type);
        let duration_minutes = query.params.get(ExcludeServedTweetIdsDuration);
        let (entries, other_platform_entries) = tokio::join!(
            self.client
                .get_recent(query.user_id, timeline_type, platform),
            self.other_platform_recent(query, timeline_type, platform, duration_minutes),
        );
        let entries = entries.unwrap_or_default();

        let who_to_follow_eligible = is_module_eligible(
            &entries,
            EntityIdType::WHO_TO_FOLLOW,
            query.params.get(WhoToFollowFatigueHours) as i64 * 3_600_000,
            query.request_time_ms,
        );

        let feed_survey_eligible = is_module_eligible(
            &entries,
            EntityIdType::ANNOTATION,
            query.params.get(FeedSurveyFatigueMinutes) as i64 * 60_000,
            query.request_time_ms,
        );

        let video_carousel_eligible = is_module_eligible(
            &entries,
            EntityIdType::VIDEO_CAROUSEL_MODULE,
            query.params.get(VideoCarouselFatigueMinutes) as i64 * 60_000,
            query.request_time_ms,
        );

        let served_ids = recently_served_ids(
            entries.iter().chain(&other_platform_entries),
            query.request_time_ms,
            duration_minutes,
            query.params.get(ExcludeServedTweetIdsNumber),
        );

        Ok(ScoredPostsQuery {
            served_history: entries,
            served_ids,
            who_to_follow_eligible,
            feed_survey_eligible,
            video_carousel_eligible,
            ..Default::default()
        })
    }"##

set_option maxRecDepth 100000 in
/-- **An edited text that takes an error for an empty history.** It gives an `Ok`, the one that the published text gives after an empty history. The
default of `entries`, an empty list, is given to the evaluator. -/
theorem hides_failure (d q : Query X) (H : Helpers X) (ms ms' : Nat) (late late' : Bool) (os : List (V X)) (e : String) :
    let W := lookupWorld d H (.returns ms late (.err (.str e))) (.returns ms' late' (.list os))
    hydrated { W with default := fun t => if t = "" then some (.list []) else W.default t } (starCalls Edited.forgivingLookup) "client" q =
      .ok (.ok (queryV (servedAnswer d H [] os q)), []) [] := by dsimp only; computes

/-! ## 2. In a pipeline -/

/-- The outcome `o` of a run is what a component returned: an `Ok` with a query, an `Err`, or a panic. A run that never ends is none of these. -/
def Says (o : Out Unit Empty (V X × List (V X))) : Option (Except String (Query X)) → Prop
  | some (.ok h) => o = .ok (.ok (queryV h), []) []
  | some (.error e) => o = .ok (.err (.str e), []) []
  | none => o = .panic []

/-- What an outcome ended with. -/
def ended : Out Unit Empty (V X × List (V X)) → Option (V X)
  | .ok (v, _) _ => some v
  | _ => none

theorem Says.ended {o : Out Unit Empty (V X × List (V X))} {r : Option (Except String (Query X))} (s : Says o r) :
    ended o = r.map fun | .ok h => .ok (queryV h) | .error e => .err (.str e) := by
  rcases r with _ | _ | _ <;> exact congrArg FieldProof.ended s

theorem Says.ok {r : Option (Except String (Query X))} {h : Query X} (s : Says (.ok (.ok (queryV h), []) []) r) : r = some (.ok h) := by
  have s := s.ended
  generalize e : queryV h = v at s
  rcases r with _ | _ | g
  · cases s
  · cases s
  · have : v = queryV g := V.ok.inj (Option.some.inj s)
    rw [queryV_inj (e.trans this)]

theorem Says.err {r : Option (Except String (Query X))} {e : String} (s : Says (.ok (.err (.str e), []) []) r) : r = some (.error e) := by
  have s := s.ended
  rcases r with _ | g | g
  · cases s
  · have : V.str e = V.str g := V.err.inj (Option.some.inj s)
    rw [V.str.inj this]
  · have s : some (V.err (.str e)) = some (V.ok (queryV g)) := s
    generalize queryV g = v at s
    cases s

/-- The three pipelines that look up the served history. -/
def historic : List Wiring := [forYou, rankedFollowing, following]

theorem historic_all : historic = pipelines.filter fun w => (w.query ++ w.dependent).any (·.type == "ServedHistoryQueryHydrator") := by decide +kernel

variable {W : Works (Query X) C} {w : Wiring}

/-- **From the lookup to the query of the pipeline.** After an error the list of served posts and two flags are as before. After an answer they come from
the history, also if that is empty. -/
theorem served_lookup (f : Follows W w) (mw : w ∈ historic) {k : Built} (hk : k ∈ w.query) (type : k.type = "ServedHistoryQueryHydrator")
    {d q : Query X} {H : Helpers X} {own : Remote (V X)} {ms' : Nat} {late' : Bool} {os : List (V X)} (on : W.on k q = true)
    (text : Says (lookedUp d H own (.returns ms' late' (.list os)) q) ((W.query k).hydrate q)) :
    let left := (W.pipeline w).query q
    (∀ ms late e, own = .returns ms late (.err (.str e)) →
      ∀ p ∈ [["served_ids"], ["who_to_follow_eligible"], ["feed_survey_eligible"]], get p left = get p q) ∧
    (∀ ms late es, own = .returns ms late (.ok (.list es)) →
      ∀ p ∈ [["served_ids"], ["who_to_follow_eligible"], ["feed_survey_eligible"]], get p left = get p (servedAnswer d H es os q)) := by
  have m : w ∈ pipelines := (by decide +kernel : ∀ w ∈ historic, w ∈ pipelines) w mw
  have mine : ∀ p ∈ [["served_ids"], ["who_to_follow_eligible"], ["feed_survey_eligible"]], p ∈ leaves ∧ p ∈ fields k.type ∧ how k.type p = some .copy ∧
      p ≠ ["video_carousel_eligible"] ∧ p ≠ ["video_carousel_hidden"] := by rw [type]; decide +kernel
  have value := fun p hp => alone_value f m (mine p hp).1 (alone_but_two w m k (in_first hk) p (mine p hp).2.1 (mine p hp).2.2.2.1 (mine p hp).2.2.2.2) q
  constructor
  · rintro ms late e rfl p hp
    rw [(served_runs d q H ms ms' late late' [] os e).2.1] at text
    rw [value p hp, said_first m hk, answer, ite_eq_left on, text.err]; rfl
  · rintro ms late es rfl p hp
    rw [(served_runs d q H ms ms' late late' es os "").1] at text
    rw [value p hp, said_first m hk, answer, ite_eq_left on, text.ok, (mine p hp).2.2.1]; rfl

/-! ## 3. Up to the filter -/

theorem served_field (q : Query X) : get ["served_ids"] q = enc q.servedIds := by computes

theorem served_eq {ids js : List Nat} (h : (enc ids : V X) = enc js) : ids = js := Option.some.inj (by rw [← Rep.dec_enc (X := X) ids, h, Rep.dec_enc])

/-- At the published switches the lookup is on in all three pipelines, and so is the filter in Phoenix, for every query. -/
theorem served_on : (∀ w ∈ historic, ∀ k ∈ w.query, k.type = "ServedHistoryQueryHydrator" → (condition k).map (·.state) = some .on) ∧
    ∀ k ∈ phoenix.filters, k.type = "PreviouslyServedPostsFilter" → (condition k).map (·.state) = some .on := by decide +kernel

theorem on_of_state {Q C : Type} {W : Works Q C} (d : W.AtDefaults) {k : Built} (s : (condition k).map (·.state) = some .on) (q : Q) : W.on k q = true := by
  cases h : condition k with
  | none => rw [h] at s; cases s
  | some c => rw [h] at s; exact (at_defaults d h q).1 (Option.some.inj s)

/-- The parsed `filter` of `PreviouslyServedPostsFilter`, with the parsed `related_post_ids_iter`. -/
def servedFilter {F : Type} (fm : Bridge.FloatModel F) (q : Bridge.Query F) (cs : List (Bridge.Cand F)) : Option (Bridge.Val F) :=
  Bridge.runFilter (Bridge.pctx fm [("related_post_ids_iter", Bridge.relatedFn fm)]) Bridge.Src.servedFilter q cs

/-- **A lookup that fails and one that finds nothing recent differ in the filter**, for every query, all posts and every other component, at the
published switches. `b` is the query that the filter reads: that of Phoenix, with whatever else in its other fields.

* After an error the filter drops every post that the client listed, with its reposts and direct replies.
* After an answer it drops what `recently_served_ids` gives, and the list of the client does not count. -/
theorem served_decides {O : Works (Query X) D} {o : Wiring} (mo : o = forYou ∨ o = rankedFollowing) (fo : Follows O o) (f : Follows W phoenix)
    (switches : O.AtDefaults ∧ W.AtDefaults) {k g : Built} (hk : k ∈ o.query) (type : k.type = "ServedHistoryQueryHydrator") (hg : g ∈ phoenix.filters)
    (gate : g.type = "PreviouslyServedPostsFilter") {d q : Query X} {H : Helpers X} {own : Remote (V X)} {ms' : Nat} {late' : Bool} {os : List (V X)}
    (text : Says (lookedUp d H own (.returns ms' late' (.list os)) q) ((O.query k).hydrate q))
    {F : Type} (fm : Bridge.FloatModel F) (b : Bridge.Query F) (cs : List (Bridge.Cand F)) :
    let read := (W.pipeline phoenix).query ((O.pipeline o).query q)
    b.served_ids = read.servedIds → W.on g read = true ∧
      (∀ ms late e, own = .returns ms late (.err (.str e)) →
        servedFilter fm b cs = some (Bridge.keeps (fun c => !(Bridge.related c).any q.servedIds.contains) cs)) ∧
      ∀ ms late es, own = .returns ms late (.ok (.list es)) →
        servedFilter fm b cs = some (Bridge.keeps (fun c => !(Bridge.related c).any (H.recent (es ++ os) q.requestTimeMs H.duration H.number).contains) cs) := by
  intro read same
  have mw : o ∈ historic := by rcases mo with rfl | rfl <;> decide +kernel
  have kept : get ["served_ids"] read = get ["served_ids"] ((O.pipeline o).query q) :=
    unwritten_stays f (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  obtain ⟨bad, good⟩ := served_lookup fo mw hk type (on_of_state switches.1 (served_on.1 o mw k hk type) q) text
  refine ⟨on_of_state switches.2 (served_on.2 g hg gate) read, fun ms late e is => ?_, fun ms late es is => ?_⟩
  · have := kept.trans (bad ms late e is _ (by decide))
    rw [served_field, served_field] at this
    rw [servedFilter, Bridge.served_source, same, served_eq this]
  · have := kept.trans (good ms late es is _ (by decide))
    rw [served_field, served_field] at this
    rw [servedFilter, Bridge.served_source, same, served_eq this]; rfl

/-! ## 4. Models of the two helpers -/

/-- One earlier response in the history: when it was served, and per entry its type with the pairs `tweet_id`, `source_tweet_id`. No `item_ids` is the
same as an empty one. -/
structure Batch where
  time : Option Int
  entries : List (String × List (Option Int × Option Int))

/-- `id as u64` for an `i64`. -/
def asU64 (i : Int) : Nat := (i % 2 ^ 64).toNat

/-- `recently_served_ids`. By hand. -/
def recentIds (h : List Batch) (now : Int) (minutes max : Nat) : List Nat :=
  (((h.filter fun b => b.time.any fun t => decide (now - minutes * 60000 ≤ t)).mergeSort fun a b => decide (b.time.getD 0 ≤ a.time.getD 0)).flatMap fun b =>
    (b.entries.filter (·.1 != "EntityIdType::VIDEO_CAROUSEL_MODULE")).flatMap fun e => e.2.flatMap fun p => (p.1.toList ++ p.2.toList).map asU64).take max

/-- `is_module_eligible`. By hand. -/
def eligible (h : List Batch) (kind : String) (gap now : Int) : Bool :=
  match ((h.filter (·.entries.any (·.1 == kind))).filterMap (·.time)).max? with
  | some t => decide (gap ≤ now - t)
  | none => true

/-- **Nothing in the window gives an empty list**, however much is in the history. -/
theorem recent_old {h : List Batch} {now : Int} {minutes : Nat} (old : ∀ b ∈ h, ∀ t, b.time = some t → t < now - minutes * 60000) (max : Nat) :
    recentIds h now minutes max = [] := by
  have : (h.filter fun b => b.time.any fun t => decide (now - minutes * 60000 ≤ t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb y
    cases e : b.time with
    | none => rw [e] at y; cases y
    | some t =>
      rw [e] at y
      have := old b hb t e
      simp only [Option.any_some, decide_eq_true_eq] at y
      omega
  rw [recentIds, this]; simp

/-- After an empty history every module may be shown. After an error none may, in a new query. -/
theorem eligible_empty (kind : String) (gap now : Int) : eligible [] kind gap now = true := rfl

end FieldProof
