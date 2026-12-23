import BlenderProof.Eval

/-!
A small outside world, for examples that the kernel runs. Numbers are tenths, so `1.0` is 10. A word is a keyword or not. The driver of
`checks/BlenderPath.py` has the same shape with real floats.
-/
namespace BlenderProof.Small
open ServerProof (FeedItem Item Query)
open ForYou

/-- What an item other than a post or a frame holds. -/
structure Thing where
  kind : String
  id : Int
  /-- For an ad: its wish for a place, its brand-safety risk, and the users and words that it avoids. -/
  place : Int := 0
  risk : String := "BsrMedium"
  handles : List Int := []
  keywords : List String := []
  deriving DecidableEq, Repr

/-- The switches of one request. -/
structure Setting where
  blender : String := "slot_spread"
  adsOnly : Bool := false
  carousel : Nat := 6
  timeGap : Nat := 3
  /-- `UserAdLoad::for_request` -/
  spacing : Option Nat := none
  first : Nat := 0
  even : Bool := false
  protectFirst : Bool := false
  keep : Nat := 10
  deriving Repr

abbrev V := Val Thing

def verdict : Int → String | 1 => "Safe" | 2 => "LowRisk" | 3 => "MediumRisk" | 4 => "HighRisk" | _ => "Unspecified"

/-- Splits at spaces, as `splitOn` does, but so that the kernel can run it. -/
def split : List Char → List Char → List String
  | w, [] => [String.ofList w.reverse]
  | w, c :: r => if c = ' ' then String.ofList w.reverse :: split [] r else split (c :: w) r
def words (s : String) : V := .struct "TokenSequence" [("words", .list ((split [] s.toList).map .str))]
def tokens (ks : List String) : V := if ks.isEmpty then .none else .some (.list (ks.map fun k => .tup [.str k, .str k]))
def hits (text word : V) : Bool := match text with | .struct _ [(_, .list ws)] => ws.any (same word) | _ => false

def field (v : V) (f : String) : V := match v with
  | .load t => match f with
    | "insert_position" => .int t.place true
    | "impression_id" => .int t.id true
    | "keywords" => .list (t.keywords.map .str)
    | "ad_adjacency_control" => .some (.struct "Control" [("handles", .list (t.handles.map (.int · true))), ("risk", .tag s!"BrandSafetyRiskLevel::{t.risk}"), ("keywords", .list (t.keywords.map .str))])
    | _ => .unit
  | .query _ => if f = "params" then .struct "Params" [] else .unit
  | _ => .unit

def loadOf (one : Nat) (keep : Nat) (s : Setting) : V := .struct "UserAdLoad" [("keep_rate", .flt keep true), ("spacing", opt (s.spacing.map nat)), ("even_spread", .bool s.even),
  ("first_slot", nat s.first), ("protect_first", .bool s.protectFirst), ("seed", nat one), ("state", .none), ("page", .none)]

def method (s : Setting) (m : String) (v : V) (as : List V) : V := match m, v, as with
  | "brand_safety_verdict", .seen p, [] => .tag s!"BrandSafetyVerdict::{verdict p.brandSafetyVerdict}"
  | "brand_safety_risk", .struct _ fs, [] => (fieldOf "risk" fs).getD .unit
  | "get", .struct "Params" _, [.tag p] => match p with
    | "AdsBlenderType" => .str s.blender
    | "VideoCarouselPosition" => nat s.carousel
    | "AdsTimeGapMinOrganicGap" => nat s.timeGap
    | "AdsTimeGapTSec" => .flt 40 true | "AdsTimeGapClampLo" => .flt 5 true | "AdsTimeGapClampHi" => .flt 20 true
    | _ => .unit
  | "is_ads_only_timeline", _, [] => .bool s.adsOnly
  -- `AdRules::keywords` and `KeywordIndex::first_match`: the first keyword that is in the text
  | "keywords", .struct _ fs, [] => match fieldOf "ad" fs with
    | .some (.load t) => if t.keywords.isEmpty then .none else .some (.struct "KeywordIndex" [("keywords", .list (t.keywords.map .str))])
    | _ => .unit
  | "first_match", .struct _ fs, [text] => match fieldOf "keywords" fs with
    | .some (.list ks) => opt (ks.find? (hits text))
    | _ => .unit
  | "contains_keyword_sequence", text, [k] => .bool (hits text k)
  | _, _, _ => .unit

/-- `UserAdLoad::for_request` gives `load`, and `frames::plan` puts each frame at its occurrence. -/
def function (load : V) (plan : List V → Nat → V) (f : String) (as : List V) : V := match f, as with
  | "tokenize_tweet_text", [.str t] => words t
  | "ad_keywords", [.load t] => tokens t.keywords
  | "tokenize_ad_keywords", [.load t] => if t.keywords.isEmpty then .none else .some (.list (t.keywords.map .str))
  | "tokens_match_any_keyword", [text, .list ks] => .bool (ks.any (hits text))
  | "UserAdLoad::for_request", _ => load
  | "frames::plan", [.list fs, .int n _] => plan fs n.toNat
  | "dropped_ad", _ | "adjacency_drop", _ => .tag "DroppedAd"
  | "serving_limitation", _ => .str ""
  | "unit_hash", _ => .flt 0 true
  | _, _ => .unit

def tenths (op : String) (a b : Nat) : Nat := match op with | "+" => a + b | "-" => a - b | "*" => a * b / 10 | "/" => a * 10 / b | "of" => a * 10 | _ => a / 10 * 10

def reads (s : Setting) : Reads Thing where
  kind t := s!"Item::{t.kind}"
  field := field
  method := method s
  function := function (loadOf 0 s.keep s) fun fs _ => .list (fs.map fun f => .tup [nat (match f with | .frame f => f.occurrence | _ => 0), f])
  literal m e := m * 10 / 10 ^ e
  float op _ a b := tenths op a b
  floatOrder _ a b := some (compare a b)
  convert _ a := a
  finite _ _ := true
  truncate _ a := a / 10

abbrev I := FeedItem Thing
def post (id : Nat) (verdict : Int := 1) (score : Nat := 0) (author : Nat := 0) (text : String := "") : I :=
  ⟨0, .post { tweetId := id, brandSafetyVerdict := verdict, score := score, authorId := author, tweetText := text }⟩
def other (kind : String) (id : Int) : I := ⟨0, .other { kind, id }⟩
def ad (id : Int) (place : Int := 0) (risk : String := "BsrMedium") (handles : List Int := []) (keywords : List String := []) : I :=
  ⟨0, .other { kind := "Ad", id, place, risk, handles, keywords }⟩
def frame (route : String) (slot : Nat) : I := ⟨0, .frame { payload := "", route, occurrence := slot, fetchRoute := route }⟩

def hidden : ServerProof.Hidden Thing := by constructor <;> exact .none

/-- A query. The texts here only pass it on. -/
def queryOf {X : Type} (unread : X) (hidden : ServerProof.Hidden X) : Query X :=
  { userId := 1, clientAppId := 0, countryCode := "", languageCode := "", seenIds := [], servedIds := [], inNetworkOnly := false, requestType := .forYou
    isBottomRequest := false, isTopRequest := false, userFeatures := ⟨[], .none, .none, .none, .none, none⟩, userRoles := [], params := ⟨unread⟩, decider := none
    requestId := 0, predictionId := 0, requestTimeMs := 0, returnBackboneScores := false, isDebugRequest := false, topicIds := [], excludedTopicIds := []
    excludeVideos := false, ipAddress := "", userAgent := "", timeZone := 0, timeZoneName := "", deviceNetworkType := 0, clientVersion := "", deviceId := ""
    mobileDeviceId := "", mobileDeviceAdId := "", deviceState := {}, dspClientContext := none, userAgeInYears := none, userCreatedAtMsec := none
    resurrectionTimeMs := none, fsRecipientInputs := none, subscriptionLevel := none, isShadowTraffic := false, isUnderTheHoodRequest := false
    underTheHoodSettingEnabled := false, underTheHoodTraceLimited := false, isPreview := false, isPolling := false, cursor := none, requestContext := ""
    pushToHomePostId := none, seedCandidatePostIds := [], hidden }
def query : Query Thing := queryOf ⟨"", 0, 0, "", [], []⟩ hidden

/-- Position, kind and ID. -/
def line (i : I) : Int × String × Int := (i.position, match i.item with
  | .post p => ("Post", p.tweetId) | .other t => (t.kind, t.id) | .frame f => (f.route, f.occurrence) | .unset => ("None", 0))

/-- What the text of the selector gives, or why it gives nothing. -/
def run (T : Texts) (s : Setting) (cs : List I) (fuel : Nat := 1000) : Res (List (Int × String × Int) × Nat) :=
  (runSelector T (reads s) fuel query cs).map fun r => (r.items.map line, r.left.length)

end BlenderProof.Small
