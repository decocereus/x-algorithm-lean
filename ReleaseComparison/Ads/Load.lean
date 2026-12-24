import LoadProof.Defaults
import ReleaseComparison.Ads.Source

/-!
**What `UserAdLoad::for_request` answers at the declared defaults of 2026-12-23**, from the same text that `LoadProof` runs for 2026-12-18.

`LoadProof.load_from_text` holds for any values of the switches. Here it gets the 18 declared defaults of the newer release. The result is `Case.load`:

* a request that is not for For You, or a Premium or Premium+ viewer: `UserAdLoad::default()`, as before;
* no viewer state: the default, but with the ID of the request as seed;
* state 6 or 7: keep rate 86 %, spacing 3, on first and on later pages;
* state 1 to 5 on a page that is not a bottom request: first slot 4;
* every other state, and state 1 to 5 on a bottom request: the numbers of the default, with a label for the metrics.

**A load is a setting for planned places. It is not a number of ads.** Which values X has set for these switches is not known, and neither is which state a viewer has. That `params.get` answers the declared default when
nobody set a switch is assumed (`Configured`), as in `LoadProof`, because `xai_feature_switches` is not published.
-/
namespace ReleaseComparison.Ads
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof (Val Reads Res nat nats opt result inFrame eval)
open SlotProof (Load defaultLoad)
open LoadProof
variable {X : Type} {R : Reads X} {q : Query X} {fs : List (String × Val X)}

/-! ## The declarations of a release -/

/-- The 18 declarations of 2026-12-18. -/
abbrev dec18 : Rs := LoadProof.Src.declarations
/-- The 18 declarations of 2026-12-23. -/
abbrev dec23 : Rs := ReleaseComparison.Ads.Src.declarations

/-- The value that the declarations `ds` give to the switch `p`. -/
def declaredBy (ds : Rs) (R : Reads X) (p : String) : Res (Val X) := match declaredIn p ds with
  | some e => result (inFrame ⟨[], "", "param"⟩ (eval texts R 3 e))
  | none => .error .stuck

/-- For the older release this is what `LoadProof` reads. -/
theorem dec18_declared (R : Reads X) (p : String) : declaredBy dec18 R p = declared R p := by
  show declaredBy LoadProof.Src.declarations R p = declared R p
  unfold declaredBy declared
  cases declaredIn p LoadProof.Src.declarations <;> rfl

theorem names23 : names dec23 = ["AdsBlenderType", "ValueModelMode", "AdsUserStateKeepPct", "AdsUserStateSpacing", "AdsUserStateFirstAdAfterPosts", "AdsPageScoreKeepPct", "AdsPageScoreSpacing", "AdsPageScoreLowThreshold",
  "AdsPageScoreHighThreshold", "AdsPageScoreTopK", "AdsUserLoadEvenSpread", "AdsTopFirstAdAfterPosts", "AdsLaterKeepPct", "EnableAdsOnlyTimeline", "AdsOnlyTimelineViewerIds", "EnableAdAdjacentServedFilter", "AdsTimeGapMinOrganicGap",
  "VideoCarouselPosition"] := rfl
/-- Both releases declare the same 18 names. -/
theorem names_same : names dec18 = names dec23 := names_are.trans names23.symm

/-- `AdsUserStateKeepPct`, by viewer state -/
abbrev keepPct : List Nat := [100, 100, 100, 100, 100, 100, 86, 86]
/-- `AdsUserStateSpacing` -/
abbrev spacingPosts : List Nat := [0, 0, 0, 0, 0, 0, 3, 3]
/-- `AdsUserStateFirstAdAfterPosts` -/
abbrev firstAdAfter : List Nat := [0, 5, 5, 5, 5, 5, 0, 0]

/-- **The three defaults that changed.** -/
theorem changed_defaults (R : Reads X) :
    (declaredBy dec18 R "AdsUserStateKeepPct" = .ok (nats []) ∧ declaredBy dec23 R "AdsUserStateKeepPct" = .ok (nats keepPct)) ∧
    (declaredBy dec18 R "AdsUserStateSpacing" = .ok (nats []) ∧ declaredBy dec23 R "AdsUserStateSpacing" = .ok (nats spacingPosts)) ∧
    (declaredBy dec18 R "AdsUserStateFirstAdAfterPosts" = .ok (nats []) ∧ declaredBy dec23 R "AdsUserStateFirstAdAfterPosts" = .ok (nats firstAdAfter)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **The other 15 have the same default in both releases.** -/
theorem same_defaults (R : Reads X) (p : String) (m : p ∈ names dec18) (h : p ∉ ["AdsUserStateKeepPct", "AdsUserStateSpacing", "AdsUserStateFirstAdAfterPosts"]) : declaredBy dec23 R p = declaredBy dec18 R p := by
  rw [names_same, names23] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd (by simp) h

/-- **The request comes with the declared defaults `ds`.** The two conditions are those of `LoadProof.Published`: seven fields of the query have values of their types, and each switch answers its declared default.
`EnableAdAdjacentServedFilter` is left out there too, since the load does not read it. -/
structure Configured (ds : Rs) (R : Reads X) (q : Query X) (fs : List (String × Val X)) : Prop where
  viewer : Viewer R q fs
  switches : ∀ p ∈ names ds, p ≠ "EnableAdAdjacentServedFilter" → declaredBy ds R p = .ok (asks R fs p)

/-- With the older declarations it is `LoadProof.Published` itself. -/
theorem dec18_is : Configured dec18 R q fs ↔ Published R q fs :=
  ⟨fun C => ⟨C.viewer, fun p m ne => show declared R p = .ok (asks R fs p) from (dec18_declared R p).symm.trans (C.switches p m ne)⟩,
   fun P => ⟨P.viewer, fun p m ne => (dec18_declared R p).trans (show declared R p = .ok (asks R fs p) from P.switches p m ne)⟩⟩

/-- **The result for 2026-12-18**, `LoadProof.default_load` in these words. -/
theorem dec18_load (C : Configured dec18 R q fs) : loadOf R q = .ok (defaultLoad R).val := default_load (dec18_is.1 C)

theorem Configured.at23 (C : Configured dec23 R q fs) (p : String) {v : Val X} (e : declaredBy dec23 R p = .ok v) (known : p ∈ names dec23 ∧ p ≠ "EnableAdAdjacentServedFilter" := by simp [names23]) : asks R fs p = v := by
  have h := C.switches p known.1 known.2
  rw [h] at e; injection e

/-! ## The request -/

/-- What `for_request` reads of a request, apart from switches. -/
structure Case where
  type : ForYou.Entry.RequestType
  /-- `is_bottom_request`: a later page. -/
  bottom : Bool
  id : Nat
  /-- `subscription_level`, as the name of its variant. `none` if there is none. -/
  level : Option String
  /-- `user_demographics.user_state`. `none` if there are no demographics. -/
  state : Option Int

/-- The fields of `q` have the values in `c`. -/
structure Shows (R : Reads X) (q : Query X) (fs : List (String × Val X)) (c : Case) : Prop where
  params : (R.field (.query q) "params").borrow = .struct "Params" fs
  type : (R.field (.query q) "request_type").borrow = .tag (ServerProof.typeTag c.type)
  bottom : (R.field (.query q) "is_bottom_request").borrow = .bool c.bottom
  id : (R.field (.query q) "request_id").borrow = nat c.id
  level : (R.field (.query q) "subscription_level").borrow = opt (c.level.map .tag)
  state : (R.field (.query q) "user_demographics").borrow = opt (c.state.map fun n => .struct "UserDemographics" [("user_state", .int n true)])
  small : ∀ n, c.state = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31

/-- Every request with fields of their types has a `Case`. -/
theorem shown (V : Viewer R q fs) : ∃ c, Shows R q fs c := by
  obtain ⟨t, h1⟩ := V.type; obtain ⟨b, h2⟩ := V.bottom; obtain ⟨n, h3⟩ := V.id; obtain ⟨l, h4⟩ := V.level; obtain ⟨u, h5, h6⟩ := V.state
  exact ⟨⟨t, b, n, l, u⟩, V.params, h1, h2, h3, h4, h5, h6⟩

/-- One of the two Premium levels. -/
def Case.premium (c : Case) : Bool := c.level = some "SubscriptionLevel::Premium" ∨ c.level = some "SubscriptionLevel::PremiumPlus"

/-- The request with the defaults of 2026-12-23, as `LoadProof` wants it. -/
abbrev asking23 (R : Reads X) (c : Case) : Asking :=
  { type := c.type, bottom := c.bottom, id := c.id, level := c.level, state := c.state, pageKeep := [], pageSpacing := [], mode := "weighted", low := R.literal 0 1, high := R.literal 0 1, topK := 20
    stateKeep := keepPct, stateSpacing := spacingPosts, stateFirst := firstAdAfter, even := false, topFirst := 0, laterKeep := 100 }

theorem says23 {c : Case} (C : Configured dec23 R q fs) (S : Shows R q fs c) : Says R q fs (asking23 R c) where
  params := S.params
  type := S.type
  bottom := S.bottom
  id := S.id
  level := S.level
  state := S.state
  pageKeep := C.at23 _ rfl
  pageSpacing := C.at23 _ rfl
  mode := C.at23 _ rfl
  low := C.at23 _ rfl
  high := C.at23 _ rfl
  topK := C.at23 _ rfl
  stateKeep := C.at23 _ rfl
  stateSpacing := C.at23 _ rfl
  stateFirst := C.at23 _ rfl
  even := C.at23 _ rfl
  topFirst := C.at23 _ rfl
  laterKeep := C.at23 _ rfl
  small := ⟨(by decide : ∀ n ∈ spacingPosts, n < 2 ^ 64), (by decide : ∀ n ∈ firstAdAfter, n < 2 ^ 64), (by decide : 0 < 2 ^ 32), S.small⟩

/-- No page tiers at these defaults. -/
theorem no_tiers23 (R : Reads X) (c : Case) : (asking23 R c).NoTiers := .inr (.inl ⟨rfl, rfl⟩)

/-! ## The numbers for a viewer state -/

/-- What a viewer state sets: the percentage of slots to keep, the spacing if one is asked for, and the first slot. -/
structure Setting where
  keep : Nat
  spacing : Option Nat
  first : Nat
  deriving DecidableEq

/-- **The table.** `b` is `is_bottom_request` and `u` is `user_state`. -/
def settingOf (b : Bool) (u : Int) : Setting :=
  if u = 6 ∨ u = 7 then ⟨86, some 3, 0⟩ else if b = false ∧ 1 ≤ u ∧ u ≤ 5 then ⟨100, none, 4⟩ else ⟨100, none, 0⟩

theorem setting_heavy (b : Bool) {u : Int} (k : u = 6 ∨ u = 7) : settingOf b u = ⟨86, some 3, 0⟩ := by unfold settingOf; exact ite_eq_left k
theorem setting_first {b : Bool} {u : Int} (h : b = false) (k : 1 ≤ u ∧ u ≤ 5) : settingOf b u = ⟨100, none, 4⟩ := by
  have n : ¬ (u = 6 ∨ u = 7) := by omega
  have y : b = false ∧ 1 ≤ u ∧ u ≤ 5 := ⟨h, k⟩
  unfold settingOf; exact (ite_eq_right n).trans (ite_eq_left y)
theorem setting_rest {b : Bool} {u : Int} (h : ¬ (u = 6 ∨ u = 7)) (k : ¬ (b = false ∧ 1 ≤ u ∧ u ≤ 5)) : settingOf b u = ⟨100, none, 0⟩ := by
  unfold settingOf; exact (ite_eq_right h).trans (ite_eq_right k)

/-! What the text reads at the place `i` of the three lists. -/

/-- The first slot for `n` posts before the first ad. -/
def slotAfter (b : Bool) (n : Nat) : Nat := if b = false then n - 1 else 0
def keepAt (i : Nat) : Nat := min (max (keepPct[i]?.getD 100) 50) 100
def spacingAt (i : Nat) : Option Nat := (spacingPosts[i]?.filter (0 < ·)).map (max · 3)
def firstAt (b : Bool) (i : Nat) : Nat := ((firstAdAfter[i]?.map (slotAfter b)).filter (0 < ·)).getD 0

/-- The table is what the text reads, for every `i32` and beyond. A state below 0 or above 7 is past the end of the lists. -/
theorem table (b : Bool) (u : Int) : keepAt (stateIndex u) = (settingOf b u).keep ∧ spacingAt (stateIndex u) = (settingOf b u).spacing ∧ firstAt b (stateIndex u) = (settingOf b u).first := by
  by_cases known : 0 ≤ u ∧ u < 8
  · have k : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
    clear known
    rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide
  · have i : 8 ≤ stateIndex u := by unfold stateIndex; split <;> omega
    have s : settingOf b u = ⟨100, none, 0⟩ := setting_rest (by omega) fun k => by obtain ⟨-, k1, k2⟩ := k; omega
    have e1 : keepPct[stateIndex u]? = none := List.getElem?_eq_none i
    have e2 : spacingPosts[stateIndex u]? = none := List.getElem?_eq_none i
    have e3 : firstAdAfter[stateIndex u]? = none := List.getElem?_eq_none i
    have r1 : keepAt (stateIndex u) = 100 := congrArg (fun o : Option Nat => min (max (o.getD 100) 50) 100) e1
    have r2 : spacingAt (stateIndex u) = none := congrArg (fun o : Option Nat => (o.filter (0 < ·)).map (max · 3)) e2
    have r3 : firstAt b (stateIndex u) = 0 := congrArg (fun o : Option Nat => ((o.map (slotAfter b)).filter (0 < ·)).getD 0) e3
    exact ⟨r1.trans (congrArg Setting.keep s).symm, r2.trans (congrArg Setting.spacing s).symm, r3.trans (congrArg Setting.first s).symm⟩

/-! ## The load -/

/-- The load for the viewer state `u`. The seed and the label are always those of the request and the state. -/
def Case.stateLoad (R : Reads X) (c : Case) (u : Int) : Load :=
  { keep := percent R (settingOf c.bottom u).keep, spacing := (settingOf c.bottom u).spacing, first := (settingOf c.bottom u).first, seed := c.id, state := some (stateName u) }

/-- **The load of a request at the defaults of 2026-12-23.** -/
def Case.load (R : Reads X) (c : Case) : Load :=
  if c.type = .forYou ∧ c.premium = false then
    match c.state with
    | none => { defaultLoad R with seed := c.id }
    | some u => c.stateLoad R u
  else defaultLoad R

theorem Case.load_other (R : Reads X) (c : Case) (h : ¬ (c.type = .forYou ∧ c.premium = false)) : c.load R = defaultLoad R := by unfold Case.load; exact ite_eq_right h
theorem Case.load_none (R : Reads X) (c : Case) (h : c.type = .forYou) (p : c.premium = false) (s : c.state = none) : c.load R = { defaultLoad R with seed := c.id } := by
  have y : c.type = .forYou ∧ c.premium = false := ⟨h, p⟩
  unfold Case.load; rw [ite_eq_left y, s] <;> rfl
theorem Case.load_some (R : Reads X) (c : Case) {u : Int} (h : c.type = .forYou) (p : c.premium = false) (s : c.state = some u) : c.load R = c.stateLoad R u := by
  have y : c.type = .forYou ∧ c.premium = false := ⟨h, p⟩
  unfold Case.load; rw [ite_eq_left y, s] <;> rfl

/-! ### `Asking.load` at these defaults -/

theorem plain_false (a : Asking) (e : a.byState = true) : a.plain = false := by simp [Asking.plain, e]
theorem load_missing (R : Reads X) (a : Asking) (p : a.premium = false) (e : a.byState = true) (s : a.state = none) : a.load R = a.base R := by simp [Asking.load, plain_false a e, p, e, s]
theorem load_state (R : Reads X) (a : Asking) {u : Int} (p : a.premium = false) (e : a.byState = true) (s : a.state = some u) : a.load R = a.forState R u := by simp [Asking.load, plain_false a e, p, e, s]

theorem later_full (a : Asking) (h : a.laterKeep = 100) : a.later = 100 := by unfold Asking.later; rw [h]; split <;> rfl
theorem waits_zero (a : Asking) : a.waits 0 = 0 := by unfold Asking.waits; split <;> rfl
theorem base_full (R : Reads X) (a : Asking) (h : a.later = 100) : a.base R = { standard R with seed := a.id, even := a.even, first := a.waits a.topFirst } := by
  unfold Asking.base
  split
  · omega
  · rfl

theorem base23 (R : Reads X) (c : Case) : (asking23 R c).base R = { defaultLoad R with seed := c.id } := by
  have w : (asking23 R c).waits (asking23 R c).topFirst = 0 := waits_zero _
  rw [base_full R _ (later_full (asking23 R c) rfl), w] <;> rfl

theorem by_state23 (R : Reads X) {c : Case} (h : c.type = .forYou) : (asking23 R c).byState = true := by
  show decide (c.type = .forYou ∧ (keepPct ≠ [] ∨ spacingPosts ≠ [] ∨ firstAdAfter ≠ [])) = true
  exact decide_eq_true ⟨h, .inl (List.cons_ne_nil _ _)⟩

theorem waits23 (R : Reads X) {c : Case} (h : c.type = .forYou) : (asking23 R c).waits = slotAfter c.bottom := by
  funext n
  show (if c.type = .forYou ∧ c.bottom = false then n - 1 else 0) = if c.bottom = false then n - 1 else 0
  simp [h]

theorem for_state23 (R : Reads X) {c : Case} (h : c.type = .forYou) (u : Int) : (asking23 R c).forState R u = c.stateLoad R u := by
  obtain ⟨n1, n2, n3⟩ := table c.bottom u
  show Load.mk (percent R (keepAt (stateIndex u))) (spacingAt (stateIndex u)) ((asking23 R c).base R).even
    (((firstAdAfter[stateIndex u]?.map (asking23 R c).waits).filter (0 < ·)).getD ((asking23 R c).base R).first) ((asking23 R c).base R).protect ((asking23 R c).base R).seed (some (stateName u)) = _
  rw [base23, waits23 R h]
  show Load.mk (percent R (keepAt (stateIndex u))) (spacingAt (stateIndex u)) false (firstAt c.bottom (stateIndex u)) false c.id (some (stateName u)) = _
  rw [n1, n2, n3] <;> rfl

/-! ## The theorems -/

variable {c : Case}

/-- **`UserAdLoad::for_request` answers `c.load` at the defaults of 2026-12-23**, for every request. -/
theorem dec23_load (C : Configured dec23 R q fs) (S : Shows R q fs c) : loadOf R q = .ok (c.load R).val := by
  have says := says23 C S
  have tiers := no_tiers23 R c
  by_cases h : c.type = .forYou
  · cases p : c.premium with
    | true =>
      rw [c.load_other R fun k => Bool.noConfusion (p.symm.trans k.2)]
      exact premium_load says tiers p
    | false =>
      rw [load_from_text says tiers]
      cases s : c.state with
      | none => rw [load_missing R (asking23 R c) p (by_state23 R h) s, base23, c.load_none R h p s]
      | some u => rw [load_state R (asking23 R c) p (by_state23 R h) s, for_state23 R h, c.load_some R h p s]
  · rw [c.load_other R fun k => h k.1]
    exact other_timelines says h

/-- The same without naming the fields. -/
theorem dec23_some_load (C : Configured dec23 R q fs) : ∃ c, Shows R q fs c ∧ loadOf R q = .ok (c.load R).val := by
  obtain ⟨c, S⟩ := shown C.viewer
  exact ⟨c, S, dec23_load C S⟩

/-- **Other kinds of request keep the default load.** -/
theorem other_kind (C : Configured dec23 R q fs) (S : Shows R q fs c) (h : c.type ≠ .forYou) : loadOf R q = .ok (defaultLoad R).val := other_timelines (says23 C S) h

/-- **Premium and Premium+ viewers keep the default load.** Any other level, or none, does not. This says nothing of which ads the ad server sends. -/
theorem premium_kept (C : Configured dec23 R q fs) (S : Shows R q fs c) (h : c.premium = true) : loadOf R q = .ok (defaultLoad R).val := premium_load (says23 C S) (no_tiers23 R c) h

/-- **Without a viewer state only the seed changes.** -/
theorem missing_state (C : Configured dec23 R q fs) (S : Shows R q fs c) (h : c.type = .forYou) (p : c.premium = false) (s : c.state = none) :
    loadOf R q = .ok ({ defaultLoad R with seed := c.id } : Load).val := by rw [dec23_load C S, c.load_none R h p s]

/-- **States 1 to 5 get first slot 4 on a page that is not a bottom request.** `AdsUserStateFirstAdAfterPosts` says 5 posts, and the slot is one less. -/
theorem first_slot_four (C : Configured dec23 R q fs) (S : Shows R q fs c) (h : c.type = .forYou) (p : c.premium = false) {u : Int} (s : c.state = some u) (k : 1 ≤ u ∧ u ≤ 5) (b : c.bottom = false) :
    loadOf R q = .ok ({ defaultLoad R with keep := percent R 100, first := 4, seed := c.id, state := some (stateName u) } : Load).val := by
  rw [dec23_load C S, c.load_some R h p s]; unfold Case.stateLoad; rw [setting_first b k] <;> rfl

/-- **States 6 and 7 get keep rate 86 / 100 and spacing 3**, on every page. The first slot stays 0. -/
theorem heavy_state (C : Configured dec23 R q fs) (S : Shows R q fs c) (h : c.type = .forYou) (p : c.premium = false) {u : Int} (s : c.state = some u) (k : u = 6 ∨ u = 7) :
    loadOf R q = .ok ({ defaultLoad R with keep := percent R 86, spacing := some 3, seed := c.id, state := some (stateName u) } : Load).val := by
  rw [dec23_load C S, c.load_some R h p s]; unfold Case.stateLoad; rw [setting_heavy c.bottom k] <;> rfl

/-- **Any other state changes the keep rate to 100 / 100, the seed and the label, and nothing else**: state 0, a state without a place in the lists, and states 1 to 5 on a bottom request. -/
theorem other_state (C : Configured dec23 R q fs) (S : Shows R q fs c) (h : c.type = .forYou) (p : c.premium = false) {u : Int} (s : c.state = some u) (n : ¬ (u = 6 ∨ u = 7)) (k : ¬ (c.bottom = false ∧ 1 ≤ u ∧ u ≤ 5)) :
    loadOf R q = .ok ({ defaultLoad R with keep := percent R 100, seed := c.id, state := some (stateName u) } : Load).val := by
  rw [dec23_load C S, c.load_some R h p s]; unfold Case.stateLoad; rw [setting_rest n k] <;> rfl

/-- States below 0 and above 7 have the label `unknown`. -/
theorem unknown_label {u : Int} (h : u < 0 ∨ 7 < u) : stateName u = "unknown" := by
  have e (k : Int) (l : 0 ≤ k ∧ k ≤ 7) : ¬ u = k := by omega
  unfold stateName
  rw [ite_eq_right (e 0 (by decide)), ite_eq_right (e 1 (by decide)), ite_eq_right (e 2 (by decide)), ite_eq_right (e 3 (by decide)), ite_eq_right (e 4 (by decide)), ite_eq_right (e 5 (by decide)), ite_eq_right (e 6 (by decide)),
    ite_eq_right (e 7 (by decide))]

/-! ### When is it still the default? -/

/-- A field of a struct. -/
def fieldIn (f : String) : Val X → Option (Val X)
  | .struct _ vs => BlenderProof.fieldOf f vs
  | _ => none

/-- **`for_request` still answers `UserAdLoad::default()` itself in exactly these cases.** A viewer without a state counts only if the ID of the request is 0, because the seed is a field of the load. -/
theorem default_iff (C : Configured dec23 R q fs) (S : Shows R q fs c) : loadOf R q = .ok (defaultLoad R).val ↔ c.type ≠ .forYou ∨ c.premium = true ∨ (c.state = none ∧ c.id = 0) := by
  constructor
  · intro e
    rw [dec23_load C S] at e
    have e : ((c.load R).val : Val X) = (defaultLoad R).val := Except.ok.inj e
    by_cases h : c.type = .forYou
    · cases p : c.premium with
      | true => exact .inr (.inl rfl)
      | false =>
        cases s : c.state with
        | none =>
          rw [c.load_none R h p s] at e
          have k : (some (.int c.id false) : Option (Val X)) = some (.int (0 : Nat) false) := congrArg (fieldIn "seed") e
          have k := (Val.int.inj (Option.some.inj k)).1
          exact .inr (.inr ⟨rfl, by omega⟩)
        | some u =>
          rw [c.load_some R h p s] at e
          have k : (some (.some (.str (stateName u))) : Option (Val X)) = some .none := congrArg (fieldIn "state") e
          have k := Option.some.inj k
          cases k
    · exact .inl h
  · intro h
    rw [dec23_load C S]
    by_cases y : c.type = .forYou ∧ c.premium = false
    · rcases h with h | h | ⟨s, z⟩
      · exact absurd y.1 h
      · exact Bool.noConfusion (h.symm.trans y.2)
      · rw [c.load_none R y.1 y.2 s, z] <;> rfl
    · rw [c.load_other R y]

/-- The load asks for all planned slots, with no spacing of its own, no even spread, no first slot and no protected slot. Seed and label may be any. -/
def Neutral (R : Reads X) (l : Load) : Prop := l.keep = R.literal 10 1 ∧ l.spacing = none ∧ l.even = false ∧ l.first = 0 ∧ l.protect = false

/-- The requests whose slot settings changed. -/
def Case.Moved (c : Case) : Prop := c.type = .forYou ∧ c.premium = false ∧ ∃ u, c.state = some u ∧ ((u = 6 ∨ u = 7) ∨ (c.bottom = false ∧ 1 ≤ u ∧ u ≤ 5))

/-- **The slot settings are still those of the default for exactly the requests that are not `Moved`.** `one` says that `100 as f64 / 100.0` is `1.0`. It is true of `f64`, and floats are parameters here. The check compiles
the Rust and sees it. -/
theorem neutral_iff (c : Case) (one : percent R 100 = R.literal 10 1) : Neutral R (c.load R) ↔ ¬ c.Moved := by
  by_cases y : c.type = .forYou ∧ c.premium = false
  · obtain ⟨h, p⟩ := y
    cases s : c.state with
    | none =>
      rw [c.load_none R h p s]
      refine ⟨fun _ m => ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      obtain ⟨-, -, u, e, -⟩ := m
      rw [s] at e; cases e
    | some u =>
      rw [c.load_some R h p s]
      constructor
      · rintro ⟨-, gap, -, first, -⟩ ⟨-, -, v, e, k⟩
        rw [s] at e
        obtain rfl := Option.some.inj e
        have gap : (settingOf c.bottom u).spacing = none := gap
        have first : (settingOf c.bottom u).first = 0 := first
        rcases k with k | ⟨b, k⟩
        · have t : (some 3 : Option Nat) = none := (congrArg Setting.spacing (setting_heavy c.bottom k)).symm.trans gap
          cases t
        · have t : (4 : Nat) = 0 := (congrArg Setting.first (setting_first b k)).symm.trans first
          omega
      · intro n
        have t : settingOf c.bottom u = ⟨100, none, 0⟩ := setting_rest (fun k => n ⟨h, p, u, s, .inl k⟩) fun k => n ⟨h, p, u, s, .inr k⟩
        exact ⟨(congrArg (fun d : Setting => percent R d.keep) t).trans one, congrArg Setting.spacing t, rfl, congrArg Setting.first t, rfl⟩
  · rw [c.load_other R y]
    exact ⟨fun _ m => y ⟨m.1, m.2.1⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **For a `Moved` request the conclusion of `LoadProof.default_load` is false**, whatever the floats are. -/
theorem not_default (C : Configured dec23 R q fs) (S : Shows R q fs c) (m : c.Moved) : loadOf R q ≠ .ok (defaultLoad R).val := by
  intro e
  rcases (default_iff C S).1 e with h | h | ⟨h, -⟩
  · exact h m.1
  · exact Bool.noConfusion (h.symm.trans m.2.1)
  · obtain ⟨-, -, u, s, -⟩ := m
    rw [h] at s; cases s

/-- **What does carry over**: the load at the newer defaults is still one that `SlotSpread` covers. So its theorems for any fair load can be used, with `c.load` in the place of the default. -/
theorem still_fair (C : Configured dec23 R q fs) (S : Shows R q fs c) : ∃ l : Load, loadOf R q = .ok l.val ∧ l.even = false ∧ (∀ g, l.spacing = some g → g < 2 ^ 62) ∧ l.first < 2 ^ 62 :=
  fair_load (says23 C S) (no_tiers23 R c) rfl (by decide : ∀ n ∈ spacingPosts, n < 2 ^ 62) (by decide : ∀ n ∈ firstAdAfter, n < 2 ^ 62)

end ReleaseComparison.Ads
