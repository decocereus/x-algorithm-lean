import PushProof.Loose
import PushProof.Changed
import OuterSourceProof.Controls

/-!
The server of `OuterSourceProof.Example` with the text of the selector in it, and with a text that forges.

X's texts are the method, both pipelines, `ScoredPostsSource`, the other seven sources, the three filters and `BlenderSelector` with its ads blenders. The clients are made up.
-/
namespace PushProof.Example
open BlenderProof (published Texts nat fieldOf)
open BlenderProof.Changed (with_)
open ServerProof (Query FeedItem)
open WiringProof PathProof ForYou
open SharedTimeline.Example (Z)
open OuterFilter.Example (reads)
open OuterSource (Kind Copy withTexts)
open OuterSource.Example (Look clients forms base asked shown base_sound push_enable runs)

/-! ## What is outside -/

/-- The variant of a payload, as `forms` writes it. The carousel of this server is `other ()`. -/
def kind : Z → String
  | .candidate _ => "Item::Ad"
  | .timeline (.con tag _) => tag
  | _ => "Item::VideoCarousel"

abbrev V := BlenderProof.Val Z

def field (v : V) (f : String) : V := match v with
  | .load (.candidate c) => match f with
    | "insert_position" => .int 1 true
    | "impression_id" => .int c.tweetId true
    | "keywords" => .list []
    | "ad_adjacency_control" => .some (.struct "Control" [("handles", .list []), ("risk", .tag "BrandSafetyRiskLevel::BsrMedium"), ("keywords", .list [])])
    | _ => .unit
  | .query _ => if f = "params" then .struct "Params" [] else .unit
  | _ => .unit
def method (m : String) (v : V) (as : List V) : V := match m, v, as with
  | "brand_safety_verdict", _, [] => .tag "BrandSafetyVerdict::Safe"
  | "brand_safety_risk", _, [] => .tag "BrandSafetyRiskLevel::BsrMedium"
  | "get", _, [.tag p] => match p with
    | "AdsBlenderType" => .str "slot_spread"
    | "VideoCarouselPosition" => nat 6
    | _ => .unit
  | "is_ads_only_timeline", _, [] => .bool false
  | "keywords", _, [] => .none
  | _, _, _ => .unit
def function (f : String) (as : List V) : V := match f, as with
  | "tokenize_tweet_text", _ => .struct "TokenSequence" [("words", .list [])]
  | "ad_keywords", _ | "tokenize_ad_keywords", _ => .none
  | "UserAdLoad::for_request", _ => .struct "UserAdLoad" [("keep_rate", .flt 10 true), ("spacing", .none), ("even_spread", .bool false), ("first_slot", nat 0), ("protect_first", .bool false),
      ("seed", nat 0), ("state", .none), ("page", .none)]
  | "frames::plan", [.list fs, _] => .list (fs.map fun f => .tup [nat 2, f])
  | "dropped_ad", _ | "adjacency_drop", _ => .tag "DroppedAd"
  | "serving_limitation", _ => .str ""
  | "unit_hash", _ => .flt 0 true
  | _, _ => .unit

def outside : BlenderProof.Reads Z where
  kind := kind
  field := field
  method := method
  function := function
  literal m e := m * 10 / 10 ^ e
  float op _ a b := BlenderProof.Small.tenths op a b
  floatOrder _ a b := some (compare a b)
  convert _ a := a
  finite _ _ := true
  truncate _ a := a / 10

theorem honest : Honest outside where
  field W v f _ := by
    show Fine W (field v f)
    unfold field; split
    · split <;> simp
    · split <;> simp
    · simp
  method W m v as _ _ := by
    show Fine W (method m v as)
    unfold method; split <;> try simp
    split <;> simp
  function W f as ha := by
    show Fine W (function f as)
    unfold function; split <;> try simp
    exact fines_map fun v m => by simpa using fines_iff.1 (show Fines W _ ∧ _ by simpa using ha).1 v m

/-- The kinds agree with what the sources write. -/
theorem named (tag : String) (v) (e : kind (forms.hold tag v) = "Item::PushToHome") : tag = "Item::PushToHome" := by
  unfold forms at e
  dsimp only at e
  split at e
  · exact absurd e (by simp [kind])
  · exact e
  · exact e
theorem known (p : OuterSource.Pushed) : kind (forms.hold "Item::PushToHome" (OuterSource.pushedV p)) = "Item::PushToHome" := rfl
theorem carousel (v : List Z) : kind (base.carousel v) ≠ "Item::PushToHome" := by
  show kind (.other ()) ≠ _; decide

/-! ## The server -/

/-- What a push item of the text's own becomes: one for post 6. -/
def made : Z := .timeline (.con "Item::PushToHome" (.int 6))

/-- **The server, with `T` as the text of its selector.** -/
def server (T : Texts) (look : Look) : Live Z := withTexts Kind.text forms (fun _ _ => clients look) false (withLoose T outside made 1000 base)

/-- **It meets each premise of `push_from_source`**, but for `T`. -/
theorem met (T : Texts) (look : Look) : (server T look).Sound ∧ (∀ h, OuterFilter.FromText (reads false) ((server T look).outer h).on ((server T look).outerRun h).leaves) ∧
    OuterSource.FromText Kind.text forms (server T look) ∧ Selects T kind (server T look) :=
  ⟨OuterSource.texts_sound (loose_sound base_sound), fun _ => ⟨runs.body, runs.on⟩, OuterSource.texts_in, loose_selects (made := made) (n := 1000) (s := base) honest⟩

/-- The feed of a request, and the pushed ID after the query was hydrated. -/
def outcome (T : Texts) (look : Look) (pushed : Option Nat) : Option (List (Int × String × Int) × Option Nat) := match (server T look).server.stages (asked pushed) [] with
  | .ok a _ => some (a.selected.map shown, a.query.pushToHomePostId)
  | _ => none

/-- The feed when the pushed post 6 is gone. -/
def without6 : List (Int × String × Int) := [(0, "Item::Prompt", 0), (0, "post", 1), (2, "frame scores", 80), (1, "post", 5), (2, "post", 7), (6, "Item::WhoToFollow", 0), (12, "Item::FeedSurvey", 0)]
/-- The feed with a push item for it. -/
def with6 : List (Int × String × Int) := [(0, "Item::PushToHome", 6), (0, "Item::Prompt", 0), (2, "frame scores", 80), (0, "post", 1), (1, "post", 5), (2, "post", 7), (6, "Item::WhoToFollow", 0),
  (12, "Item::FeedSurvey", 0)]

theorem finished {T : Texts} {look : Look} {pushed : Option Nat} {l p} (e : outcome T look pushed = some (l, p)) :
    ∃ t r, (server T look).ForYouDid [] (asked pushed) t r ∧ r.query.pushToHomePostId = p ∧ r.selected.map shown = l := by
  unfold outcome at e
  split at e
  · next a t done =>
    obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did (met T look).1 done
    have e := Option.some.inj e
    exact ⟨u, r, did, congrArg (·.2) e, congrArg (·.1) e⟩
  · cases e

end PushProof.Example
