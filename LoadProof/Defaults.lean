import LoadProof.State
import SlotProof.Requests

/-!
**From the published declarations to what `SlotSpread` assumes.**

`Published` says that every switch in `Src.declarations` answers what `param!` declares, and that five fields of the query have values of their types. From this and the texts follow the default
load, a timeline that is not for ads only, and the setting `slot_spread`. `SlotSpread.published_load` assumes all three.
-/
namespace LoadProof
open Bridge (Rs)
open ServerProof (FeedItem Query)
open BlenderProof SlotProof ForYou
variable {X : Type} {R : Reads X} {q : Query X} {fs : List (String × Val X)} {a : Asking}

/-! ## Requests without page tiers -/

/-- **For a request that is not for For You, `for_request` answers the default load**, whatever the switches say. Of the other pipelines only Ranked Following asks it. The selector of Following has another ads blender and
never calls this function. -/
theorem other_timelines (S : Says R q fs a) (h : a.type ≠ .forYou) : loadOf R q = .ok (defaultLoad R).val := by
  rw [load_from_text S (.inl h)]
  simp [Asking.load, Asking.plain, Asking.byState, Asking.waits, Asking.later, h, standard, defaultLoad]

/-- **For a Premium or Premium+ viewer `for_request` answers the default load**, whatever the switches of the load say, if there are no page tiers. This says nothing of which ads the ad server sends to them. -/
theorem premium_load (S : Says R q fs a) (none_ : a.NoTiers) (h : a.premium = true) : loadOf R q = .ok (defaultLoad R).val := by
  rw [load_from_text S none_]; simp [Asking.load, h, standard, defaultLoad]

/-- What `SlotSpread` needs of a load. So its results hold for more than the default, as long as there are no page tiers and `AdsUserLoadEvenSpread` is off. -/
theorem fair_load (S : Says R q fs a) (none_ : a.NoTiers) (even : a.even = false) (gaps : ∀ n ∈ a.stateSpacing, n < 2 ^ 62) (firsts : ∀ n ∈ a.stateFirst, n < 2 ^ 62) :
    ∃ l : SlotProof.Load, loadOf R q = .ok l.val ∧ l.even = false ∧ (∀ g, l.spacing = some g → g < 2 ^ 62) ∧ l.first < 2 ^ 62 := by
  have t := S.small.2.2.1
  have w (n : Nat) (h : n < 2 ^ 62) : a.waits n < 2 ^ 62 := by unfold Asking.waits; split <;> omega
  have base : (a.base R).even = false ∧ (a.base R).spacing = none ∧ (a.base R).first = a.waits a.topFirst := by unfold Asking.base; split <;> exact ⟨even, rfl, rfl⟩
  have fine (l : Load) (h : l = standard R ∨ l = a.base R) : l.even = false ∧ (∀ g, l.spacing = some g → g < 2 ^ 62) ∧ l.first < 2 ^ 62 := by
    rcases h with rfl | rfl
    · exact ⟨rfl, fun _ h => (by cases h), (by decide : 0 < 2 ^ 62)⟩
    · exact ⟨base.1, fun _ h => (by rw [base.2.1] at h; cases h), by rw [base.2.2]; exact w _ (by omega)⟩
  refine ⟨_, load_from_text S none_, ?_⟩
  unfold Asking.load
  repeat' split
  · exact fine _ (.inl rfl)
  · exact fine _ (.inr rfl)
  · next u _ =>
    refine ⟨base.1, fun g h => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show ((a.stateSpacing[_]?).filter _).map _ = some g from h)
      have := gaps x (List.mem_of_getElem? (Option.filter_eq_some_iff.1 hx).1); omega
    · show Option.getD _ _ < _
      cases h : ((a.stateFirst[if u < 0 then 2 ^ 64 - 1 else u.toNat]?).map a.waits).filter (0 < ·) with
      | none => show (a.base R).first < _; rw [base.2.2]; exact w _ (by omega)
      | some x =>
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
        exact w _ (firsts y (List.mem_of_getElem? hy))
  · exact fine _ (.inr rfl)

/-! ## The published defaults -/

def names : Rs → List String | .cons (.feature n _ _) r => n :: names r | _ => []

/-- Five fields of the query have values of their types. Which values is left open. -/
structure Viewer (R : Reads X) (q : Query X) (fs : List (String × Val X)) : Prop where
  params : (R.field (.query q) "params").borrow = .struct "Params" fs
  type : ∃ t : Entry.RequestType, (R.field (.query q) "request_type").borrow = .tag (ServerProof.typeTag t)
  bottom : ∃ b, (R.field (.query q) "is_bottom_request").borrow = .bool b
  id : ∃ n : Nat, (R.field (.query q) "request_id").borrow = nat n
  level : ∃ l : Option String, (R.field (.query q) "subscription_level").borrow = opt (l.map .tag)
  state : ∃ u : Option Int, (R.field (.query q) "user_demographics").borrow = opt (u.map fun n => .struct "UserDemographics" [("user_state", .int n true)]) ∧ ∀ n, u = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31
  user : ∃ n : Nat, (R.field (.query q) "user_id").borrow = nat n

/-- **The request comes with the published configuration.** Each switch that is declared in `Src.declarations` answers its declared default. Left out is the switch of `AdAdjacentServedFilter`, which neither the
load nor the blender reads. It has a condition of its own where it matters. -/
structure Published (R : Reads X) (q : Query X) (fs : List (String × Val X)) : Prop where
  viewer : Viewer R q fs
  switches : ∀ p ∈ names Src.declarations, p ≠ "EnableAdAdjacentServedFilter" → AtDefault R fs p

theorem names_are : names Src.declarations = ["AdsBlenderType", "ValueModelMode", "AdsUserStateKeepPct", "AdsUserStateSpacing", "AdsUserStateFirstAdAfterPosts", "AdsPageScoreKeepPct", "AdsPageScoreSpacing", "AdsPageScoreLowThreshold",
  "AdsPageScoreHighThreshold", "AdsPageScoreTopK", "AdsUserLoadEvenSpread", "AdsTopFirstAdAfterPosts", "AdsLaterKeepPct", "EnableAdsOnlyTimeline", "AdsOnlyTimelineViewerIds", "EnableAdAdjacentServedFilter", "AdsTimeGapMinOrganicGap",
  "VideoCarouselPosition"] := rfl

section
variable (P : Published R q fs)
include P

theorem Published.at_ (p : String) {v : Val X} (e : declared R p = .ok v) (known : p ∈ names Src.declarations ∧ p ≠ "EnableAdAdjacentServedFilter" := by simp [names_are]) : asks R fs p = v := by
  have h := P.switches p known.1 known.2
  unfold AtDefault at h; rw [h] at e; injection e

theorem Published.says : ∃ a, Says R q fs a ∧ a.NoTiers ∧ a.plain = true := by
  obtain ⟨t, h1⟩ := P.viewer.type; obtain ⟨b, h2⟩ := P.viewer.bottom; obtain ⟨n, h3⟩ := P.viewer.id; obtain ⟨l, h4⟩ := P.viewer.level; obtain ⟨u, h5, h6⟩ := P.viewer.state
  have at_ := fun p v e k => P.at_ p (v := v) e k
  refine ⟨⟨t, b, n, l, u, [], [], "weighted", R.literal 0 1, R.literal 0 1, 20, [], [], [], false, 0, 100⟩, ?_, .inr (.inl ⟨rfl, rfl⟩), ?_⟩
  · exact { params := P.viewer.params, type := h1, bottom := h2, id := h3, level := h4, state := h5
            pageKeep := P.at_ _ rfl, pageSpacing := P.at_ _ rfl, mode := P.at_ _ rfl, low := P.at_ _ rfl, high := P.at_ _ rfl, topK := P.at_ _ rfl, stateKeep := P.at_ _ rfl, stateSpacing := P.at_ _ rfl
            stateFirst := P.at_ _ rfl, even := P.at_ _ rfl, topFirst := P.at_ _ rfl, laterKeep := P.at_ _ rfl
            small := ⟨by simp, by simp, (by decide : 0 < 2 ^ 32), h6⟩ }
  · simp [Asking.plain, Asking.byState, Asking.waits, Asking.later]

/-- **With the published switches `UserAdLoad::for_request` answers `UserAdLoad::default()`**, for every viewer, page and timeline. This is what `SlotSpread.published_load` assumes. -/
theorem default_load : loadOf R q = .ok (defaultLoad R).val := by
  obtain ⟨a, S, none_, plain⟩ := P.says
  rw [load_from_text S none_]; simp [Asking.load, plain, standard, defaultLoad]
end

/-! ## `is_ads_only_timeline` -/

/-- **Both switches decide it**: the timeline is for ads only if `EnableAdsOnlyTimeline` is on and the viewer is on the list. -/
theorem ads_only_runs {on : Bool} {ids : List Nat} {user : Nat} (h1 : (R.field (.query q) "params").borrow = .struct "Params" fs) (h2 : asks R fs "EnableAdsOnlyTimeline" = .bool on) (h3 : asks R fs "AdsOnlyTimelineViewerIds" = nats ids)
    (h4 : (R.field (.query q) "user_id").borrow = nat user) : adsOnlyOf R q = .ok (.bool (on && ids.contains user)) := by
  have h5 : borrowFields fs = fs := by have := congrArg Val.borrow h1; rw [borrow_borrow, h1] at this; simpa [Val.borrow] using this.symm
  have has : ∀ ids : List Nat, (ids.map (nat : Nat → Val X)).any (same (nat user)) = ids.contains user := by
    intro ids; induction ids with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.any_cons, ih, List.contains_cons]; congr 1
      show ((user : Int) == (x : Int)) = _; rw [Bool.eq_iff_iff]; simp; omega
  unfold asks nats at *
  have run : runText (eval texts R (0+20)) "ScoredPostsQuery" "query" Src.isAdsOnly [.query q] [] = .ok (.bool (on && ids.contains user)) [] := by
    simp only [Src.isAdsOnly]
    cases on <;> loads [h1, h2, h3, h4, h5, has]
  show (match runText (eval texts R (0+20)) "ScoredPostsQuery" "query" Src.isAdsOnly [.query q] [] with | .ok v _ => .ok v | .no w => .error w | _ => .error .stuck : Res (Val X)) = _
  rw [run]

theorem not_ads_only (P : Published R q fs) : adsOnlyOf R q = .ok (.bool false) := by
  obtain ⟨n, h⟩ := P.viewer.user
  exact (ads_only_runs (ids := []) P.viewer.params (P.at_ _ rfl) (P.at_ _ rfl) h)

/-! ## The world of the blender -/

/-- **The world of the blender answers these two calls as their texts do.** `BlenderProof` takes both answers from outside. -/
structure Linked (R : Reads X) (q : Query X) : Prop where
  load : loadOf R q = .ok (R.function "UserAdLoad::for_request" [.query q]).borrow
  adsOnly : adsOnlyOf R q = .ok (R.method "is_ads_only_timeline" (.query q) []).borrow

/-- `R` with the two texts in it. -/
def withLoad (R : Reads X) : Reads X := { R with
  function := fun f vs => match f, vs with
    | "UserAdLoad::for_request", [.query q] => match loadOf R q with | .ok v => v | .error _ => .unit
    | _, _ => R.function f vs
  method := fun m v vs => match m, v, vs with
    | "is_ads_only_timeline", .query q, [] => match adsOnlyOf R q with | .ok v => v | .error _ => .unit
    | _, _, _ => R.method m v vs }

/-- **Any world can have the two texts**, so `Linked` contradicts nothing. -/
theorem with_load_linked (S : Says R q fs a) (none_ : a.NoTiers) {on : Bool} {ids : List Nat} {user : Nat} (h2 : asks R fs "EnableAdsOnlyTimeline" = .bool on) (h3 : asks R fs "AdsOnlyTimelineViewerIds" = nats ids)
    (h4 : (R.field (.query q) "user_id").borrow = nat user) : Linked (withLoad R) q where
  load := by
    have S' : Says (withLoad R) q fs a := { S with }
    rw [load_from_text S' none_]
    show _ = Except.ok (Val.borrow (match loadOf R q with | .ok v => v | .error _ => .unit))
    rw [load_from_text S none_]
    show _ = Except.ok (Val.borrow (Load.val (X := X) _))
    rw [Load.look]; rfl
  adsOnly := by
    rw [ads_only_runs (R := withLoad R) S.params h2 h3 h4]
    show _ = Except.ok (Val.borrow (match adsOnlyOf R q with | .ok v => v | .error _ => .unit))
    rw [ads_only_runs S.params h2 h3 h4]; rfl

/-- What is left to assume about the page and its ads. No text here gives it. `frames::plan` is in the release (`frames/plan.rs`) and is not run here: it takes at most eight frames, and none for a slot after the end
of the list, which the check pins and `fits` allows. The fields of ads come from the ad server. -/
structure Page (R : Reads X) (cs : List (FeedItem X)) (place key : X → Int) (plan : Nat → List (Nat × Entry.Frame)) : Prop where
  planned : ∀ len, (R.function "frames::plan" [.list ((partsOf R cs).frames.map .frame), nat len]).borrow = planV (plan len)
  fits : ∀ len, (plan len).length < 2 ^ 63 ∧ ∀ f ∈ plan len, f.1 < 2 ^ 63
  typed : Typed R place
  hash : Hashes R
  near : Near place (adsOf R cs)
  named : Named R key
  few : cs.length < 2 ^ 61

variable {cs : List (FeedItem X)} {place key : X → Int} {plan : Nat → List (Nat × Entry.Frame)}

theorem published_world (P : Published R q fs) (L : Linked R q) (G : Page R cs place key plan) : World R q cs "slot_spread" 6 plan where
  switches := ⟨3, fs, ⟨P.viewer.params, by have := L.adsOnly; rw [not_ads_only P] at this; injection this with this; exact this.symm, P.at_ "AdsBlenderType" rfl, false, P.at_ "AdsTimeGapMinOrganicGap" rfl⟩, P.at_ "VideoCarouselPosition" rfl⟩
  small := by decide
  planned := G.planned
  fits := G.fits

/-- **The request that `SlotSpread` is about, with nothing assumed of its load.** -/
theorem published_request (P : Published R q fs) (L : Linked R q) (G : Page R cs place key plan) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known) : Request R q cs place key (defaultLoad R) 6 plan :=
  default_request (published_world P L G) kinds (by have := L.load; rw [default_load P] at this; injection this with this; exact this.symm) G.typed G.hash G.near G.named G.few
end LoadProof
