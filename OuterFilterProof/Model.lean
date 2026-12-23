import OuterFilterProof.Eval

/-!
What the three filters do, as functions of feed items. `Organic`, `Push` and `Adjacent` prove that the texts give exactly this.
-/
namespace OuterFilter
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type}

def adOf (R : Reads X) (i : FeedItem X) : Option (X × Ad) := match i.item with | .other x => (R.ad x).map (x, ·) | _ => none
def isAd (R : Reads X) (i : FeedItem X) : Bool := (adOf R i).isSome
def postOf (i : FeedItem X) : Option Entry.Post := match i.item with | .post p => some p | _ => none

/-! ## `OrganicSameAuthorAdFilter` -/

/-- Author, reposted author and ancestor authors of each organic post. 0 stands for no user. -/
def organicAuthors (cs : List (FeedItem X)) : List Nat :=
  ((cs.filterMap postOf).flatMap fun p => [p.authorId, p.retweetedUserId] ++ p.ancestorUsers).filter (0 < ·)

/-- Everything but an ad whose author is one of `authors`. A negative author is nobody. -/
def freshAuthor (R : Reads X) (authors : List Nat) (i : FeedItem X) : Bool := match adOf R i with
  | some (_, a) => !(isU64 a.author && authors.contains a.author.toNat)
  | none => true

def organic (R : Reads X) (cs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) :=
  (cs.filter (freshAuthor R (organicAuthors cs)), cs.filter (!freshAuthor R (organicAuthors cs) ·))

/-! ## `PushToHomeDedupFilter` -/

/-- Everything but the post `id` and its reposts. -/
def notPushed (id : Nat) (i : FeedItem X) : Bool := match postOf i with
  | some p => p.tweetId != id && p.retweetedTweetId != id
  | none => true

/-- `u64::MAX` is what the text takes without an ID. Then the filter is off. -/
def pushId (q : Query X) : Nat := q.pushToHomePostId.getD 18446744073709551615

def push_ (q : Query X) (cs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) :=
  (cs.filter (notPushed (pushId q)), cs.filter (!notPushed (pushId q) ·))

/-! ## `AdAdjacentServedFilter` -/

inductive Side | above | below deriving DecidableEq, Repr

def isServed (served : List Nat) (i : FeedItem X) : Bool := (postOf i).any fun p => served.contains p.tweetId

/-- A post that an ad may stand next to: not served before, and no brand-safety rule against it. -/
def eligible (R : Reads X) (served : List Nat) (x : X) (p : Entry.Post) : Bool :=
  !served.contains p.tweetId && !R.avoid p && !R.refuses "should_drop_bsr_low" x p && !R.refuses "should_drop_handle" x p &&
    !R.refuses "should_drop_keyword" x p

section
variable (R : Reads X) (served : List Nat)

/-- The item before position `i`. -/
def before (xs : List (FeedItem X)) (i : Nat) : Option (FeedItem X) := if 1 ≤ i then xs[i-1]? else none

/-- The first ad with a served post next to it, from position `i` on. `ys` are the items from there. The side above counts first. -/
def firstFrom (xs : List (FeedItem X)) : List (FeedItem X) → Nat → Option (Nat × Side)
  | [], _ => none
  | y :: ys, i =>
    if isAd R y then
      if (before xs i).any (isServed served) then some (i, .above)
      else if xs[i+1]?.any (isServed served) then some (i, .below)
      else firstFrom xs ys (i+1)
    else firstFrom xs ys (i+1)

def nextToAd (xs : List (FeedItem X)) (c : Nat) : Bool := (before xs c).any (isAd R) || xs[c+1]?.any (isAd R)

/-- Where `find_swap_in_candidate` looks for a post, in this order. The ad's neighbours are left out. -/
def order (len i : Nat) (side : Side) : List Nat :=
  let left := (List.range' 0 (i-1)).reverse
  let right := List.range' (i+2) (len - (i+2))
  match side with | .above => left ++ right | .below => right ++ left

/-- The post at `c` can be moved next to the ad `x`. -/
def movable (xs : List (FeedItem X)) (x : X) (c : Nat) : Bool :=
  !nextToAd R xs c && (xs[c]?.bind postOf).any (eligible R served x)

def findSwap (xs : List (FeedItem X)) (i : Nat) (side : Side) : Option Nat :=
  (xs[i]?.bind (adOf R)).bind fun a => (order xs.length i side).find? (movable R served xs a.1)

/-- Where the moved post goes, once it is taken out. -/
def target (i c : Nat) : Side → Nat
  | .above => if c < i then i - 1 else i
  | .below => if c < i then i else i + 1

/-- The post at `c` moves between the ad at `i` and its served neighbour. -/
def moved (xs : List (FeedItem X)) (i : Nat) (side : Side) (c : Nat) : List (FeedItem X) :=
  match xs[c]? with
  | some p => (xs.eraseIdx c).insertIdx (target i c side) p
  | none => xs

/-- The feed, the ads that were dropped, and whether a post moved. -/
structure Settled (X : Type) where
  items : List (FeedItem X)
  dropped : List (FeedItem X) := []
  swapped : Bool := false

/-- One round. `none`: no ad has a served neighbour. -/
def round (xs : List (FeedItem X)) : Option (Settled X) :=
  (firstFrom R served xs xs 0).map fun (i, side) => match findSwap R served xs i side with
    | some c => ⟨moved xs i side c, [], true⟩
    | none => ⟨xs.eraseIdx i, xs[i]?.toList, false⟩

/-- At most `n` rounds. `none`: that was not enough. -/
def settle : Nat → List (FeedItem X) → Option (Settled X)
  | 0, _ => none
  | n+1, xs => match round R served xs with
    | none => some ⟨xs, [], false⟩
    | some r => (settle n r.items).map fun s => ⟨s.items, r.dropped ++ s.dropped, r.swapped || s.swapped⟩

/-- Ads at the end, and then ads at the start. The second part is what goes, in the order in which it goes. -/
def trim (xs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) :=
  let back := xs.reverse.takeWhile (isAd R)
  let rest := (xs.reverse.dropWhile (isAd R)).reverse
  (rest.dropWhile (isAd R), back ++ rest.takeWhile (isAd R))

/-- `item.position = i as i32` for each item. -/
def numbered (xs : List (FeedItem X)) : List (FeedItem X) := xs.mapIdx fun i x => { x with position := i32 i }

/-- What follows the rounds. -/
def finish (s : Settled X) : List (FeedItem X) × List (FeedItem X) :=
  let t := if s.dropped.isEmpty then (s.items, []) else trim R s.items
  let gone := s.dropped ++ t.2
  (if s.swapped || !gone.isEmpty then numbered t.1 else t.1, gone)

/-- Enough rounds for `cs`. See `settle_done`. -/
def enough (cs : List (FeedItem X)) : Nat := 2 * cs.length + 1

def adjacent (q : Query X) (cs : List (FeedItem X)) : List (FeedItem X) × List (FeedItem X) :=
  if q.servedIds.isEmpty then (cs, []) else ((settle R q.servedIds (enough cs) cs).map (finish R)).getD (cs, [])
end

/-! ## A small feed -/
namespace Small

/-- An ad is its ID and author. No brand-safety rule applies, unless the post has the verdict 4 or 5. -/
abbrev reads : Reads (Option Ad) where
  ad x := x
  avoid p := p.brandSafetyVerdict == 4 || p.brandSafetyVerdict == 5
  refuses _ _ _ := false
  flag _ _ := false
  context s := s

abbrev I := FeedItem (Option Ad)
def post (at_ : Int) (id : Nat) (author : Nat := 0) (of : Nat := 0) (verdict : Int := 0) : I := ⟨at_, .post { tweetId := id, authorId := author, retweetedTweetId := of, brandSafetyVerdict := verdict }⟩
def ad (at_ : Int) (id : Int) (author : Int := 0) : I := ⟨at_, .other (some ⟨id, author⟩)⟩
/-- A prompt, a survey or the like. -/
def other (at_ : Int) : I := ⟨at_, .other none⟩

def hidden {X : Type} : ServerProof.Hidden X := by constructor <;> exact .none

/-- A query with these served posts and this pushed post. No text reads the other fields. -/
def queryOf {X : Type} (x : X) (served : List Nat) (pushed : Option Nat := none) : Query X :=
  { userId := 1, clientAppId := 0, countryCode := "", languageCode := "", seenIds := [], servedIds := served, inNetworkOnly := false, requestType := .forYou
    isBottomRequest := false, isTopRequest := false, userFeatures := ⟨[], .none, .none, .none, .none, none⟩, userRoles := [], params := ⟨x⟩, decider := none
    requestId := 0, predictionId := 0, requestTimeMs := 0, returnBackboneScores := false, isDebugRequest := false, topicIds := [], excludedTopicIds := []
    excludeVideos := false, ipAddress := "", userAgent := "", timeZone := 0, timeZoneName := "", deviceNetworkType := 0, clientVersion := "", deviceId := ""
    mobileDeviceId := "", mobileDeviceAdId := "", deviceState := {}, dspClientContext := none, userAgeInYears := none, userCreatedAtMsec := none
    resurrectionTimeMs := none, fsRecipientInputs := none, subscriptionLevel := none, isShadowTraffic := false, isUnderTheHoodRequest := false
    underTheHoodSettingEnabled := false, underTheHoodTraceLimited := false, isPreview := false, isPolling := false, cursor := none, requestContext := ""
    pushToHomePostId := pushed, seedCandidatePostIds := [], hidden := hidden }
abbrev query (served : List Nat) (pushed : Option Nat := none) : Query (Option Ad) := queryOf none served pushed

/-- Position, kind, ID. -/
def line (i : I) : Int × String × Int := (i.position, match i.item with
  | .post p => ("post", p.tweetId) | .other (some a) => ("ad", a.postId) | .other none => ("other", 0) | .frame _ => ("frame", 0) | .unset => ("unset", 0))
def show_ (r : List I × List I) : List (Int × String × Int) × List (Int × String × Int) := (r.1.map line, r.2.map line)
def ran (r : Ran (List I × List I)) : Ran (List (Int × String × Int) × List (Int × String × Int)) := match r with
  | .gives r => .gives (show_ r) | .panics => .panics | .tired => .tired | .stuck => .stuck

end Small
end OuterFilter
