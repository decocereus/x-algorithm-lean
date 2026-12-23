import LoadProof.Whole

/-!
**A server with the published switches**, whose blender gets its load from the text of `user_load.rs`.

It is `OuterComposition.Example.server` with other answers for the blender. There a few switches had an answer and the load was written down. Here every switch in `Src.declarations` answers its declared default,
unless `Setup.sets` sets it, and `UserAdLoad::for_request` and `is_ads_only_timeline` answer what their texts give (`withLoad`). Posts, ads and prompts are made up as before.
-/
namespace LoadProof.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof
open OuterComposition
open OuterComposition.Example (Z V Case thing forms clients U noReplies)
open OutputProof.Linked (Held)
open BlenderProof (Val nat opt Reads)
open SharedTimeline (liveLinked)
open ForYou

structure Setup where
  c : Case := {}
  /-- Switches that somebody has set. -/
  sets : List (String × V) := []
  level : Option String := none
  user : Option Int := none

/-- The fields that `for_request` reads have values, and an ad wishes for a place below 2^31. The rest is as before. -/
def field (S : Setup) (v : V) (f : String) : V := match v with
  | .load x => if f = "insert_position" then .int ((thing x).place % 2 ^ 31) true else OuterComposition.Example.field (.load x) f
  | .query q => match f with
    | "params" => .struct "Params" []
    | "request_type" => .tag (ServerProof.typeTag q.requestType)
    | "is_bottom_request" => .bool q.isBottomRequest
    | "request_id" => nat q.requestId
    | "user_id" => nat q.userId
    | "subscription_level" => opt (S.level.map .tag)
    | "user_demographics" => opt (S.user.map fun n => .struct "UserDemographics" [("user_state", .int n true)])
    | _ => .unit
  | _ => .unit

def switch (S : Setup) (p : String) : V := match S.sets.lookup p with
  | some v => v
  | none => if p = "EnableAdAdjacentServedFilter" then .bool S.c.adjacent else if p = "EnableOrganicSameAuthorAdFilter" then .bool true else
    match declared (OuterComposition.Example.blender S.c) p with | .ok v => v | .error _ => .unit

/-- `unit_hash` is 0 for every second slot and 0.9 for the others. No frame is planned. -/
def bare (S : Setup) : Reads Z := { OuterComposition.Example.blender S.c with
  field := field S
  method := fun m v as => match m, v, as with
    | "get", .struct "Params" _, [.tag p] => switch S p
    | _, _, _ => OuterComposition.Example.method S.c m v as
  function := fun f as => match f, as with
    | "unit_hash", [_, .int k _] => .flt (if k % 2 = 0 then 0 else 9) true
    | "unit_hash", _ => .flt 0 true
    | "frames::plan", _ => .list []
    | _, _ => OuterComposition.Example.function f as }

def blender (S : Setup) : Reads Z := withLoad (bare S)

def world (S : Setup) : World forms := { OuterComposition.Example.world S.c with blender := blender S, named := (OuterComposition.Example.world S.c).named }

/-! ## It meets the assumptions -/

/-- The setup is the published one: no switch is set but perhaps that of the third filter, and the state of the user is an `i32`. -/
structure Setup.Plain (S : Setup) : Prop where
  sets : S.sets = []
  user : ∀ n, S.user = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31

variable {S : Setup}

theorem at_default (h : S.Plain) {R : Reads Z} (is : R = bare S ∨ R = blender S) (p : String) (m : p ∈ names Src.declarations) (ne : p ≠ "EnableAdAdjacentServedFilter") : AtDefault R [] p := by
  have e : switch S p = match declared (OuterComposition.Example.blender S.c) p with | .ok v => v | .error _ => .unit := by
    unfold switch; rw [h.sets]
    have : p ≠ "EnableOrganicSameAuthorAdFilter" := fun e => by subst e; revert m; decide +kernel
    simp [ne, this]
  have a : asks R [] p = (switch S p).borrow := by rcases is with rfl | rfl <;> rfl
  unfold AtDefault
  rw [a, e]
  rw [names_are] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases is with rfl | rfl <;> rfl

theorem viewer (h : S.Plain) {R : Reads Z} (is : R = bare S ∨ R = blender S) (q : Query Z) : Viewer R q [] := by
  have f : R.field = field S := by rcases is with rfl | rfl <;> rfl
  constructor <;> rw [f]
  · rfl
  · exact ⟨q.requestType, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨q.requestId, rfl⟩
  · exact ⟨S.level, by show (opt (S.level.map (.tag : _ → V))).borrow = _; cases S.level <;> rfl⟩
  · exact ⟨S.user, by show (opt (S.user.map fun n => (.struct "UserDemographics" [("user_state", .int n true)] : V))).borrow = _; cases S.user <;> rfl, h.user⟩
  · exact ⟨q.userId, rfl⟩

theorem published (h : S.Plain) (q : Query Z) : Published (blender S) q [] := ⟨viewer h (.inr rfl) q, at_default h (.inr rfl)⟩
theorem published_bare (h : S.Plain) (q : Query Z) : Published (bare S) q [] := ⟨viewer h (.inl rfl) q, at_default h (.inl rfl)⟩

theorem linked (h : S.Plain) (q : Query Z) : Linked (blender S) q := by
  obtain ⟨a, says, none_, -⟩ := (published_bare h q).says
  exact with_load_linked says none_ (on := false) (ids := []) (user := q.userId) ((published_bare h q).at_ _ rfl) ((published_bare h q).at_ _ rfl) rfl

theorem page (cs : List (FeedItem Z)) (few : cs.length < 2 ^ 61) : Page (blender S) cs (fun x => (thing x).place % 2 ^ 31) (fun x => (thing x).id) fun _ => [] where
  planned _ := rfl
  fits _ := ⟨by decide, fun _ m => by cases m⟩
  typed := {
    verdict := fun p => ⟨_, rfl⟩
    control := fun x => .inr ⟨[("handles", .list []), ("risk", .tag "BrandSafetyRiskLevel::BsrMedium"), ("keywords", .list [])], [], rfl, rfl, _, rfl⟩
    wish := fun x => rfl
    keywords := fun x a b => .inl rfl }
  hash a b := ⟨_, rfl⟩
  near a _ b _ := by
    have := Int.emod_nonneg (thing a).place (show (2 ^ 31 : Int) ≠ 0 by decide)
    have := Int.emod_lt_of_pos (thing b).place (show (0 : Int) < 2 ^ 31 by decide)
    show _ % _ - _ % _ < _; omega
  named x := rfl
  few := few

/-! ## The server -/

theorem agrees (S : Setup) (h : S.sets = []) : Agrees (world S).filters (OuterComposition.Example.outer S.c) where
  organic q := by
    have : (world S).filters.flag q "EnableOrganicSameAuthorAdFilter" = truth (switch S "EnableOrganicSameAuthorAdFilter") := rfl
    rw [this]; unfold switch; rw [h]; rfl
  adjacent q := by
    have : (world S).filters.flag q "EnableAdAdjacentServedFilter" = truth (switch S "EnableAdAdjacentServedFilter") := rfl
    rw [this]; unfold switch; rw [h]; rfl
  bottom := (OuterComposition.Example.agrees S.c).bottom
  pushed := (OuterComposition.Example.agrees S.c).pushed
  quiet := (OuterComposition.Example.agrees S.c).quiet

/-- `OuterComposition.Example.server`, with this world. -/
def server (S : Setup) : Live Z := assembled (fun _ => world S) (fun _ _ => clients S.c) 1000 (OuterComposition.Example.base S.c)

/-- **It meets what `request_to_response` assumes.** -/
theorem met (S : Setup) (h : S.sets = []) : (liveLinked U (server S)).Sound ∧ FromTexts forms (fun _ => world S) (server S) ∧
    ReplyProof.Pair.InPhoenix (fun _ => SharedTimeline.pairOf U noReplies) (liveLinked U (server S)) ∧ SharedTimeline.Quiet (server S) := by
  have b := OuterComposition.Example.base_sound S.c
  have m := assembled_meets (W := fun _ => world S) (C := fun _ _ => clients S.c) (n := 1000) (s := liveLinked U (OuterComposition.Example.base S.c)) b.1 fun _ => agrees S h
  have z : SharedTimeline.Quiet (OuterComposition.Example.base S.c) := SharedTimeline.server_quiet (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨m.1, ⟨m.2.sources, m.2.filters, m.2.selector⟩, b.2, ⟨z.outer, z.inner⟩⟩

/-- Twelve ads that wish for the places 1, 4, 7, …, by accounts that are in no post. -/
def twelve : List (Int × Int × Int) := (List.range 12).map fun i : Nat => (100 + (i : Int), 900 + (i : Int), 1 + 3 * (i : Int))

end LoadProof.Example
