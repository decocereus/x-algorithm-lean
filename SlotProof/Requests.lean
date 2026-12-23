import SlotProof.Feed
import BlenderProof.Reach
import BlenderProof.Changed

/-!
**Requests in the small world.** Any list of posts, ads, modules and frames there meets what the general theorem asks for, so it is about something. `default_request` is for any world with the published load. Then single pages that the kernel runs, and the same pages with changed texts.
-/
namespace SlotProof
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open BlenderProof ForYou Small

/-- Settings without `even_spread`. -/
structure Plain (s : Setting) : Prop where
  blender : s.blender = "slot_spread"
  ads : s.adsOnly = false
  even : s.even = false
  gap : ∀ g, s.spacing = some g → g < 2 ^ 62
  first : s.first < 2 ^ 62
  carousel : s.carousel < 2 ^ 64

/-- The published defaults. -/
theorem default_plain : Plain {} := ⟨rfl, rfl, rfl, by simp, by decide, by decide⟩

theorem small_typed (s : Setting) : Typed (Small.reads s) Thing.place where
  verdict p := ⟨_, rfl⟩
  control x := .inr ⟨[("handles", .list (x.handles.map (.int · true))), ("risk", .tag s!"BrandSafetyRiskLevel::{x.risk}"), ("keywords", .list (x.keywords.map .str))], x.handles.map (.int · true), by
    show (Small.field (.load x) "ad_adjacency_control").borrow = _
    have h1 : ∀ l : List Int, borrows (l.map (fun i => (.int i true : Small.V))) = l.map fun i => .int i true := fun l => by rw [borrows_map, List.map_map]; rfl
    have h2 : ∀ l : List String, borrows (l.map (.str : _ → Small.V)) = l.map .str := fun l => by rw [borrows_map, List.map_map]; rfl
    simp [Small.field, Val.borrow, borrowFields, h1, h2], rfl, _, rfl⟩
  wish x := rfl
  keywords x a b := by
    have h2 : ∀ l : List String, borrows (l.map (.str : _ → Small.V)) = l.map .str := fun l => by rw [borrows_map, List.map_map]; rfl
    show (if x.keywords.isEmpty then (.none : Small.V) else .some (.struct "KeywordIndex" [("keywords", .list (x.keywords.map .str))])).borrow = .none ∨ ∃ fs, (if x.keywords.isEmpty then (.none : Small.V) else .some (.struct "KeywordIndex" [("keywords", .list (x.keywords.map .str))])).borrow = .some (.struct "KeywordIndex" fs) ∧ _
    by_cases h : x.keywords.isEmpty = true
    · exact .inl (by rw [ite_eq_left h]; rfl)
    · refine .inr ⟨[("keywords", .list (x.keywords.map .str))], by rw [ite_eq_right h]; simp [Val.borrow, borrowFields, h2], fun t => ?_⟩
      show (opt ((x.keywords.map (.str : _ → Small.V)).find? (hits t))).borrow = .none ∨ ∃ w, (opt ((x.keywords.map (.str : _ → Small.V)).find? (hits t))).borrow = .some (.str w)
      cases e : (x.keywords.map (.str : _ → Small.V)).find? (hits t) with
      | none => exact .inl rfl
      | some v =>
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
        exact .inr ⟨w, rfl⟩

/-- The load of a setting. -/
def loadIn (s : Setting) : Load := { keep := s.keep, spacing := s.spacing, even := s.even, first := s.first, protect := s.protectFirst }

/-- The frames of a list of items. -/
def framesOf {X : Type} (cs : List (FeedItem X)) : List Entry.Frame := cs.filterMap fun i => match i.item with | .frame f => some f | _ => none
theorem parts_frames {X : Type} (R : Reads X) (cs : List (FeedItem X)) : (partsOf R cs).frames = framesOf cs := by
  unfold partsOf
  suffices ∀ P : Parts X, (cs.foldl (Parts.add R) P).frames = P.frames ++ framesOf cs by simpa using this {}
  induction cs with
  | nil => intro P; simp [framesOf]
  | cons i cs ih =>
    intro P
    rw [List.foldl_cons, ih]
    obtain ⟨z, it⟩ := i
    cases it with
    | frame f => simp [Parts.add, framesOf]
    | post p => simp [Parts.add, framesOf]
    | unset => simp [Parts.add, framesOf]
    | other x =>
      have : (Parts.add R P ⟨z, .other x⟩).frames = P.frames := by unfold Parts.add; dsimp only; repeat' first | rfl | split
      rw [this]; simp [framesOf]

/-- **Any page of posts, ads, modules and frames**, in any order, makes a request of the general theorem, if the first four wishes are less than 2^31 apart. -/
theorem small_request {s : Setting} (P : Plain s) (cs : List Small.I) (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → (Small.reads s).kind x ∈ known) (slots : ∀ i ∈ cs, ∀ f, i.item = .frame f → f.occurrence < 2 ^ 63)
    (near : Near Thing.place (adsOf (Small.reads s) cs)) (few : cs.length < 2 ^ 61) :
    Request (Small.reads s) Small.query cs Thing.place Thing.id (loadIn s) s.carousel fun _ => (framesOf cs).map fun f => (f.occurrence, f) where
  world :=
    { switches := ⟨s.timeGap, [], ⟨rfl, by show Val.bool _ = _; rw [P.ads], by show Val.str _ = _; rw [P.blender], false, rfl⟩, rfl⟩
      small := P.carousel
      planned := fun len => by
        rw [parts_frames]
        show (Val.list (((framesOf cs).map (Val.frame : _ → Small.V)).map fun f => .tup [nat (match f with | .frame f => f.occurrence | _ => 0), f])).borrow = _
        rw [List.map_map]
        simp only [Val.borrow, borrows_map, List.map_map]
        congr 1; rw [List.map_map]; exact List.map_congr_left fun f _ => rfl
      fits := fun _ => ⟨by have : (framesOf cs).length ≤ cs.length := List.length_filterMap_le ..
                           rw [List.length_map]; omega, fun _ m => by
        obtain ⟨f, mf, rfl⟩ := List.mem_map.1 m
        obtain ⟨⟨z, it⟩, mi, e⟩ := List.mem_filterMap.1 mf
        cases it <;> simp at e
        subst e; exact slots _ mi _ rfl⟩ }
  known := kinds
  load := by
    show (Small.loadOf 0 s.keep s).borrow = _
    unfold loadOf loadIn Load.val; cases s.spacing <;> rfl
  fair :=
    { typed := small_typed s
      hash := fun _ _ => ⟨0, rfl⟩
      near
      even := P.even
      gap := P.gap
      first := P.first
      posts := Nat.lt_of_le_of_lt (List.length_filterMap_le ..) few
      ads := Nat.lt_of_le_of_lt (List.length_filterMap_le ..) few }
  named x := rfl
  room := by omega

/-! ### The published load, in any world -/

/-- `UserAdLoad::default()` -/
def defaultLoad {X : Type} (R : Reads X) : Load := { keep := R.literal 10 1 }

/-- **What is left to assume at the published defaults.** If `UserAdLoad::for_request` answers `UserAdLoad::default()`, which it does unless a switch for the ad load is set, then nothing has to be assumed of the load. -/
theorem default_request {X : Type} {R : Reads X} {q : Query X} {cs : List (FeedItem X)} {place key : X → Int} {p : Nat} {plan : Nat → List (Nat × Entry.Frame)} (W : World R q cs "slot_spread" p plan)
    (kinds : ∀ i ∈ cs, ∀ x, i.item = .other x → R.kind x ∈ known)
    (load : (R.function "UserAdLoad::for_request" [.query q]).borrow = .struct "UserAdLoad" [("keep_rate", .flt (R.literal 10 1) true), ("spacing", .none), ("even_spread", .bool false), ("first_slot", .int 0 false),
      ("protect_first", .bool false), ("seed", .int 0 false), ("state", .none), ("page", .none)])
    (typed : Typed R place) (hash : Hashes R) (near : Near place (adsOf R cs)) (named : Named R key) (few : cs.length < 2 ^ 61) : Request R q cs place key (defaultLoad R) p plan where
  world := W
  known := kinds
  load := load
  fair := { typed, hash, near, even := rfl, gap := fun _ h => (by cases h), first := (by decide : 0 < 2 ^ 62), posts := Nat.lt_of_le_of_lt (List.length_filterMap_le ..) few, ads := Nat.lt_of_le_of_lt (List.length_filterMap_le ..) few }
  named
  room := by omega
end SlotProof
