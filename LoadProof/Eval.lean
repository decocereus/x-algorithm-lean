import LoadProof.Source

/-!
The texts of `Source`, run by the evaluator of the blender (`BlenderProof.eval`), and what the switches of a request say.

In `BlenderProof` the answer of `UserAdLoad::for_request` comes from outside. Here it is computed. What is still outside is what these texts ask for:
the value of a switch (`params.get`), four fields of the query, and the arithmetic of `f64`.
-/
namespace LoadProof
open Bridge (Rs)
open ServerProof (Query)
open BlenderProof SlotProof ForYou
variable {X : Type}

/-! ## The texts -/

/-- `Self` in a struct expression, read as `t`. The evaluator does not know the type of a function that is called by name. -/
def asType (t : String) : Rs → Rs
  | .fn n ps r b => .fn n ps r (asType t b)
  | .blk b => .blk (asType t b)
  | .cons a b => .cons (asType t a) (asType t b)
  | .call f as => .call f (asType t as)
  | .struct n fs b => .struct (if n = "Self" then t else n) fs b
  | e => e

def functions (f : String) : Option Rs := match f with
  | "UserAdLoad::default" => some (asType "UserAdLoad" Src.defaultLoad)
  | "PageScoreTiers::from_query" => some (asType "PageScoreTiers" Src.fromQuery)
  | "is_enabled" => some Src.isEnabled
  | "later_keep_pct" => some Src.laterKeepPct
  | "top_first_slot" => some Src.topFirstSlot
  | "top_page_slot" => some Src.topPageSlot
  | "state_name" => some Src.stateName
  | "array::from_fn" => some Src.arrayFromFn
  | "usize::try_from" => some Src.usizeTryFrom
  | "u64::from" => some Src.u64From
  | _ => none
def constants (p : String) : Option Rs := match p with
  | "MIN_KEEP_PCT" => some BlenderProof.Src.minKeepPct
  | "MIN_REQUESTED_GAP" => some BlenderProof.Src.minRequestedGap
  | "PROD_VALUE_MODEL" => some Src.prodValueModel
  | "usize::MAX" => some Src.usizeMax
  | _ => none
def texts : Texts := ⟨fun _ f => (functions f).map ("user_load", ·), fun _ _ => none, constants⟩

/-- The fields of `UserAdLoad` in the order of its declaration. A struct expression with `..base` gives them in another one, which in Rust makes no difference. -/
def fieldNames : List String := ["keep_rate", "spacing", "even_spread", "first_slot", "protect_first", "seed", "state", "page"]
def inOrder : Val X → Val X
  | .struct n fs => .struct n (fieldNames.filterMap fun f => (fieldOf f fs).map (f, ·))
  | v => v

/-- **`UserAdLoad::for_request(query)`**, from its text. -/
def loadOf (R : Reads X) (q : Query X) : Res (Val X) := (result (runText (eval texts R 60) "UserAdLoad" "user_load" Src.forRequest [.query q])).map inOrder
/-- **`query.is_ads_only_timeline()`**, from its text. -/
def adsOnlyOf (R : Reads X) (q : Query X) : Res (Val X) := result (runText (eval texts R 20) "ScoredPostsQuery" "query" Src.isAdsOnly [.query q])

/-! ## The declarations -/

/-- The expression that `param!` declares as the default of `p`. -/
def declaredIn (p : String) : Rs → Option Rs
  | .cons (.feature n _ e) r => if n = p then some e else declaredIn p r
  | _ => none
/-- The value of that expression. -/
def declared (R : Reads X) (p : String) : Res (Val X) := match declaredIn p Src.declarations with
  | some e => result (inFrame ⟨[], "", "param"⟩ (eval texts R 3 e))
  | none => .error .stuck

/-- What `params.get(p)` answers for this request, where `fs` is what the answer of the switches holds. -/
def asks (R : Reads X) (fs : List (String × Val X)) (p : String) : Val X := (R.method "get" (.struct "Params" fs) [.tag p]).borrow

/-- **The switch `p` has its published value.** `xai_feature_switches` is not published. That it answers the declared default when nobody has set the switch is an assumption. -/
def AtDefault (R : Reads X) (fs : List (String × Val X)) (p : String) : Prop := declared R p = .ok (asks R fs p)

/-- The declared defaults. Two of them are floats, and which float a literal is comes from outside. -/
theorem declared_values (R : Reads X) :
    declared R "AdsBlenderType" = .ok (.str "slot_spread") ∧ declared R "ValueModelMode" = .ok (.str "weighted") ∧
    declared R "AdsUserStateKeepPct" = .ok (.list []) ∧ declared R "AdsUserStateSpacing" = .ok (.list []) ∧ declared R "AdsUserStateFirstAdAfterPosts" = .ok (.list []) ∧
    declared R "AdsPageScoreKeepPct" = .ok (.list []) ∧ declared R "AdsPageScoreSpacing" = .ok (.list []) ∧
    declared R "AdsPageScoreLowThreshold" = .ok (.flt (R.literal 0 1) true) ∧ declared R "AdsPageScoreHighThreshold" = .ok (.flt (R.literal 0 1) true) ∧
    declared R "AdsPageScoreTopK" = .ok (nat 20) ∧ declared R "AdsUserLoadEvenSpread" = .ok (.bool false) ∧ declared R "AdsTopFirstAdAfterPosts" = .ok (nat 0) ∧
    declared R "AdsLaterKeepPct" = .ok (nat 100) ∧ declared R "EnableAdsOnlyTimeline" = .ok (.bool false) ∧ declared R "AdsOnlyTimelineViewerIds" = .ok (.list []) ∧
    declared R "EnableAdAdjacentServedFilter" = .ok (.bool false) ∧ declared R "AdsTimeGapMinOrganicGap" = .ok (nat 3) ∧ declared R "VideoCarouselPosition" = .ok (nat 6) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## What a request says -/

/-- The fields and switches that the load depends on, with the types of the release. -/
structure Asking where
  type : Entry.RequestType
  bottom : Bool
  id : Nat
  /-- `SubscriptionLevel`, as the name of its variant. -/
  level : Option String
  /-- `user_demographics.user_state` -/
  state : Option Int
  pageKeep : List Nat
  pageSpacing : List Nat
  mode : String
  low : Nat
  high : Nat
  topK : Nat
  stateKeep : List Nat
  stateSpacing : List Nat
  stateFirst : List Nat
  even : Bool
  topFirst : Nat
  laterKeep : Nat

/-- **The request `q` says `a`.** Every field and every switch has a value of its type. Which value is left open. -/
structure Says (R : Reads X) (q : Query X) (fs : List (String × Val X)) (a : Asking) : Prop where
  params : (R.field (.query q) "params").borrow = .struct "Params" fs
  type : (R.field (.query q) "request_type").borrow = .tag (ServerProof.typeTag a.type)
  bottom : (R.field (.query q) "is_bottom_request").borrow = .bool a.bottom
  id : (R.field (.query q) "request_id").borrow = nat a.id
  level : (R.field (.query q) "subscription_level").borrow = opt (a.level.map .tag)
  state : (R.field (.query q) "user_demographics").borrow = opt (a.state.map fun n => .struct "UserDemographics" [("user_state", .int n true)])
  pageKeep : asks R fs "AdsPageScoreKeepPct" = nats a.pageKeep
  pageSpacing : asks R fs "AdsPageScoreSpacing" = nats a.pageSpacing
  mode : asks R fs "ValueModelMode" = .str a.mode
  low : asks R fs "AdsPageScoreLowThreshold" = .flt a.low true
  high : asks R fs "AdsPageScoreHighThreshold" = .flt a.high true
  topK : asks R fs "AdsPageScoreTopK" = nat a.topK
  stateKeep : asks R fs "AdsUserStateKeepPct" = nats a.stateKeep
  stateSpacing : asks R fs "AdsUserStateSpacing" = nats a.stateSpacing
  stateFirst : asks R fs "AdsUserStateFirstAdAfterPosts" = nats a.stateFirst
  even : asks R fs "AdsUserLoadEvenSpread" = .bool a.even
  topFirst : asks R fs "AdsTopFirstAdAfterPosts" = nat a.topFirst
  laterKeep : asks R fs "AdsLaterKeepPct" = nat a.laterKeep
  /-- `Vec<u64>`, `u32`, and an index from an `i32`. -/
  small : (∀ n ∈ a.stateSpacing, n < 2 ^ 64) ∧ (∀ n ∈ a.stateFirst, n < 2 ^ 64) ∧ a.topFirst < 2 ^ 32 ∧ ∀ n, a.state = some n → -2 ^ 31 ≤ n ∧ n < 2 ^ 31

end LoadProof
