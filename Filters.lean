import Std

/-!
Every file in home-mixer/filters at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122, the order in which each published
pipeline runs them, and what those orders imply.

IDs are `UInt64`, socialgraph IDs are `Int64`, and the holdout hash uses
wrapping machine arithmetic, as upstream. Stored `f64` values are exact
rationals plus NaN and infinities. Clocks, bloom filters, tokenizers, author
rules, float division and the learned carousel ranking are functions in `Ext`,
so theorems hold for every behavior of those services. notes/Filters.md lists
the boundaries. checks/Filters.py pins the source and compares both languages.
-/
namespace XFilters

/-! ## Runner: candidate-pipeline/filter.rs and candidate_pipeline.rs -/

structure Filter (Q C : Type) where
  name : String
  enable : Q → Bool := fun _ => true
  run : Q → List C → List C × List C

-- FilterResult::partition
def partition (keep : C → Bool) (xs : List C) : List C × List C :=
  (xs.filter keep, xs.filter (!keep ·))

-- A filter that decides each candidate on its own.
def gate (name : String) (enable : Q → Bool) (keep : Q → C → Bool) : Filter Q C :=
  { name, enable, run := fun q => partition (keep q) }

-- CandidatePipeline::run_filters. Enabled filters are collected before the loop.
def runFilters (fs : List (Filter Q C)) (q : Q) (xs : List C) : List C × List C :=
  (fs.filter (·.enable q)).foldl
    (fun s f => let r := f.run q s.1; (r.1, s.2 ++ r.2)) (xs, [])

def survivors (fs : List (Filter Q C)) (q : Q) (xs : List C) := (runFilters fs q xs).1

/-! ## Values -/

-- A stored f64. Comparisons on these are exact. Rounding belongs to `Ext`.
inductive F64 where
  | nan | ninf | fin (r : Rat) | pinf
  deriving DecidableEq, Repr

def F64.lt : F64 → F64 → Bool
  | nan, _ | _, nan => false
  | fin a, fin b => a < b
  | ninf, ninf | pinf, pinf => false
  | ninf, _ | _, pinf => true
  | _, _ => false

def F64.le (a b : F64) : Bool := a != .nan && b != .nan && !F64.lt b a

-- Served types that a filter or its helpers name. Others keep only identity.
inductive Served where
  | inNetwork | phoenix | cold | zeroFav | moe | popularVideo | simclusters
  | popularTopics | popularPosts | tweetMixer | other (n : Nat)
  deriving DecidableEq, Repr

inductive Action where
  | notEvaluated | allow | drop | interstitial | downrank | tombstone | avoid
  deriving DecidableEq, Repr

inductive Verdict where
  | safe | low | medium | high
  deriving DecidableEq, Repr

inductive RequestType where
  | forYou | rankedFollowing | following | scoredPosts | phoenixScores
  deriving DecidableEq, Repr

inductive ReqCtx where
  | pullToRefresh | launch | signup | foregroundTruncate | gap | other
  deriving DecidableEq, Repr

inductive NsfwLevel where
  | some | heavy | other
  deriving DecidableEq, Repr

-- PostCandidate, restricted to the fields that decide filtering.
structure Cand where
  id : UInt64
  author : UInt64
  text : String := ""
  replyTo : Option UInt64 := none
  retweetOf : Option UInt64 := none
  retweetUser : Option UInt64 := none
  quoted : Option UInt64 := none
  quotedUser : Option UInt64 := none
  quotedText : Option String := none
  ancestorTexts : List String := []
  served : Option Served := none
  sources : List Served := []
  inNetwork : Option Bool := none
  ancestors : List UInt64 := []
  ancestorUsers : List UInt64 := []
  conversation : Option UInt64 := none
  ancestorVideo : Option Bool := none
  minVideoMs : Option Int := none
  quotedMaxVideoMs : Option Int := none
  score : Option F64 := none
  visibility : Option Action := none
  dropAncillary : Option Bool := none
  subscription : Option UInt64 := none
  authorBlocksViewer : Option Bool := none
  quotedBlocksViewer : Option Bool := none
  topics : Option (List Int) := none
  rawTopics : Option (List Int) := none
  favs : Option Int := none
  replies : Option Int := none
  reposts : Option Int := none
  quotes : Option Int := none
  views : Option Nat := none
  reports : Option Nat := none        -- with notInterested, one optional record upstream
  notInterested : Option Nat := none
  nsfwAuthor : Option Bool := none
  softNsfw : Option Bool := none
  carouselExtra : Bool := false
  hasVideo : Option Bool := none
  mediaCount : Option Int := none
  openScore : Option F64 := none
  aspect : Option F64 := none
  mediaId : Option UInt64 := none
  md5 : Option (List String) := none
  semanticIds : Option (List Int) := none
  brand : Option Verdict := none
  labels : List Nat := []
  deriving DecidableEq, Repr

-- CandidateHelpers::get_original_tweet_id and get_original_author_id
def Cand.original (c : Cand) : UInt64 := c.retweetOf.getD c.id
def Cand.originalAuthor (c : Cand) : UInt64 := c.retweetUser.getD c.author

-- Published defaults from params/param.rs. A feature switch can replace any of them.
structure Params where
  enableAdAdjacentServedFilter : Bool := false
  enableFairShareRanking : Bool := true
  phoenixScoresResultSize : Nat := 2800
  enableFavHoldout : Bool := false
  enableInventoryHoldout : Bool := false
  inventoryHoldoutOriginalsPercent : Nat := 0
  inventoryHoldoutRepliesPercent : Nat := 0
  inventoryHoldoutRetweetsPercent : Nat := 0
  enableNewUserMinEngagementFilter : Bool := false
  newUserMinEngagementFilterConditions : List String := []
  newUserMinEngagementFilterMaxAccountAgeSecs : Nat := 1800
  newUserMinEngagementFilterMaxResurrectionAgeSecs : Nat := 1800
  newUserMinEngagementFilterMetric : String := "fav"
  newUserMinEngagementFilterUseRatio : Bool := true
  newUserMinEngagementThreshold : F64 := .fin 0.004
  enableNewUserSoftNsfwFilter : Bool := false
  newUserSoftNsfwFilterMaxAccountAgeSecs : Nat := 604800
  newUserSoftNsfwFilterMaxScoringSeqLength : Nat := 100
  enableNonNsfwConsumerSoftNsfwFilter : Bool := false
  enableSimclustersSource : Bool := true
  enablePhoenixOonReplies : Bool := false
  phoenixOonRepliesRootOnly : Bool := false
  enableOrganicSameAuthorAdFilter : Bool := true
  crossAccountSeenInNetworkExemption : String := "none"
  enableServedFilterAllRequests : Bool := true
  viewerZeroFavCodivertIsTreatment : Bool := false
  enableVideoCarousel : Bool := false
  videoCarouselPosition : Nat := 6
  enableVideoCarouselTakeFromFeed : Bool := false
  enableVideoCarouselHighRiskFilter : Bool := true
  enableVideoCarouselMediumRiskFilter : Bool := true
  enableVideoCarouselAuthorDedupe : Bool := true
  videoCarouselSemanticIdDedupeLevels : Nat := 3
  enableVideoCarouselEmbeddingDedupe : Bool := true
  enableVideoCarouselMoeOnly : Bool := false
  enableVideoCarouselPopularOnly : Bool := false

-- Scored posts and ads after the inner pipeline, from the home-mixer protobufs.
-- Zero means absent for the optional IDs.
structure FPost where
  id : UInt64
  author : UInt64 := 0
  retweetOf : UInt64 := 0
  retweetUser : UInt64 := 0
  quotedUser : UInt64 := 0
  replyTo : UInt64 := 0
  ancestors : List UInt64 := []
  ancestorUsers : List UInt64 := []
  verdict : Verdict := .safe
  sfa : Option F64 := none
  text : String := ""
  deriving DecidableEq, Repr

inductive Risk where
  | unknown | low | ias | medium | high
  deriving DecidableEq, Repr

structure Ad where
  postId : Int64
  author : Int64 := 0
  risk : Risk := .unknown
  handles : List Int64 := []
  keywords : List String := []
  deriving DecidableEq, Repr

inductive Item where
  | post (p : FPost)
  | ad (a : Ad)
  | other (n : Nat)
  deriving DecidableEq, Repr

-- Unpublished helpers and remote answers. Times are nanoseconds.
structure Ext where
  now : Nat := 0
  created : UInt64 → Option Nat := fun _ => none
  accountAge : UInt64 → Option Nat := fun _ => none
  usePrefilter : List String → Bool := fun _ => false
  mayMatch : List String → String → Bool := fun _ _ => true
  mutes : List String → String → Bool := fun _ _ => false
  authorTreatment : UInt64 → Bool := fun _ => false
  ofInt : Int → F64 := fun i => .fin i
  div : F64 → F64 → F64 := fun _ _ => .nan
  parseF64 : String → Option F64 := fun _ => none
  rankVideos : List Cand → List Cand := id
  embeds : Cand → Bool := fun _ => false
  similar : Cand → Cand → Bool := fun _ _ => false
  adKeyword : Ad → FPost → Bool := fun _ _ => false
  sidEnabled : Bool := false
  excludedLabels : List Nat := []

structure Query where
  user : UInt64
  requestType : RequestType := .forYou
  isBottom : Bool := false
  context : ReqCtx := .other
  servedIds : List UInt64 := []
  seenIds : List UInt64 := []
  impressed : List UInt64 := []
  ownBloom : List (UInt64 → Bool) := []
  crossBloom : List (UInt64 → Bool) := []
  blocked : List Int64 := []
  muted : List Int64 := []
  subscribed : List Int64 := []
  followed : List Int64 := []
  mutedKeywords : List String := []
  topics : List Int := []
  excludedTopics : List Int := []
  excludeVideos : Bool := false
  hasCached : Bool := false
  hasSequence : Bool := true
  sequenceLength : Option Nat := none
  rankerKilled : Bool := false
  resurrection : Option Int := none
  requestTimeMs : Int := 0
  nsfwLevel : Option NsfwLevel := none
  pushToHome : Option UInt64 := none
  carouselEligible : Bool := false
  carouselHidden : Bool := false
  seenVideos : List UInt64 := []
  p : Params := {}
  x : Ext := {}

abbrev PostFilter := Filter Query Cand
abbrev FeedFilter := Filter Query Item

def Query.isTopic (q : Query) := !q.topics.isEmpty
def Query.isBulkTopic (q : Query) := decide (q.topics.length > 6)
def Query.hasExcluded (q : Query) := !q.excludedTopics.isEmpty

/-! ## Topic tables: topic_ids_filter.rs -/

namespace Topic
abbrev SCIENCE_TECHNOLOGY : Int := 1000000000000000001
abbrev ENTERTAINMENT : Int := 1000000000000000002
abbrev BUSINESS_FINANCE : Int := 1000000000000000003
abbrev SPORTS : Int := 1000000000000000004
abbrev XAI_POLITICS : Int := 1925952771733262336
abbrev XAI_AI : Int := 1925953013547450368
abbrev XAI_GAMING : Int := 1925949766673797120
abbrev XAI_CRYPTOCURRENCY : Int := 1925949693290295298
abbrev XAI_US_IRAN_WAR : Int := 2000000000000000001
abbrev XAI_STOCKS_ECONOMY : Int := 2000000000000000002
abbrev XAI_NEWS : Int := 1925949634972626944
abbrev XAI_NATURAL_DISASTERS : Int := 1925952795854745601
abbrev XAI_MOVIES_TV : Int := 1925949788068909057
abbrev XAI_STREAMING : Int := 1925950455806369792
abbrev XAI_MUSIC : Int := 1925949604224196608
abbrev XAI_DANCE : Int := 1925950383899267072
abbrev XAI_CELEBRITY : Int := 1925949555071176704
abbrev XAI_ANIME : Int := 1925949503837798401
abbrev XAI_SOCCER : Int := 1925950498420469760
abbrev XAI_BUNDESLIGA : Int := 1925951257107206144
abbrev XAI_LA_LIGA : Int := 1925951079100928001
abbrev XAI_LIGUE1 : Int := 1925951305895272448
abbrev XAI_UEFA_CL : Int := 1925951334777233408
abbrev XAI_UEFA_EL : Int := 1925951366175813632
abbrev XAI_UEFA_ECL : Int := 1925951417010753536
abbrev XAI_BASKETBALL : Int := 1925950530842464256
abbrev XAI_NBA : Int := 1925951454121967616
abbrev XAI_WNBA : Int := 1925951561211023361
abbrev XAI_AMERICAN_FOOTBALL : Int := 1925950554133446656
abbrev XAI_NCAA_FOOTBALL : Int := 1925951645872975873
abbrev XAI_NFL : Int := 1925951614067650560
abbrev XAI_BASEBALL : Int := 1925950576740675584
abbrev XAI_MLB : Int := 1925951672561319936
abbrev XAI_TENNIS : Int := 1925950625835008001
abbrev XAI_CRICKET : Int := 1925950653035151360
abbrev XAI_IPL : Int := 1925951866464006145
abbrev XAI_MMA : Int := 1925950600140718080
abbrev XAI_WWE : Int := 1925950864117702656
abbrev XAI_BOXING : Int := 1925950713982537888
abbrev XAI_GOLF : Int := 1925950690574180352
abbrev XAI_RACING : Int := 1943810034309246976
abbrev XAI_FORMULA1 : Int := 1925950746756800513
abbrev XAI_NASCAR : Int := 1925951703007858688
abbrev XAI_ICE_HOCKEY : Int := 1925950813043662848
abbrev XAI_NHL : Int := 1925951775544061952
abbrev XAI_OLYMPICS : Int := 1943811470724153345
abbrev XAI_RUGBY : Int := 1925950895595876352
abbrev XAI_CYCLING : Int := 1925950926910582786
abbrev XAI_SKIING : Int := 1925950954962096130
abbrev XAI_SNOWBOARDING : Int := 1925950982346682368
abbrev XAI_HEALTH_FITNESS : Int := 1925949856834588672
abbrev XAI_NUTRITION : Int := 1925953366091350017
abbrev XAI_WORKOUTS : Int := 1925953337020555264
abbrev XAI_TRAVEL : Int := 1925949812844769280
abbrev XAI_AVIATION : Int := 1925950031476957184
abbrev XAI_FOOD : Int := 1925949835649126400
abbrev XAI_COOKING : Int := 1925953199694819328
abbrev XAI_BAKING : Int := 1925953282146451456
abbrev XAI_RESTAURANTS : Int := 1925953243223339009
abbrev XAI_DRINKS : Int := 1925953310894252033
abbrev XAI_MEMES : Int := 1925949876694556672
abbrev XAI_BEAUTY : Int := 1925950199861538818
abbrev XAI_FASHION : Int := 1925949932181082112
abbrev XAI_NATURE_OUTDOORS : Int := 1925950228047216640
abbrev XAI_PETS : Int := 1925950249245282304
abbrev XAI_CATS : Int := 1925953794732433408
abbrev XAI_DOGS : Int := 1925953826281902080
abbrev XAI_HOME_GARDEN : Int := 1925950341452845057
abbrev XAI_ART : Int := 1925949898106540032
abbrev XAI_RELIGION : Int := 1925949956008878080
abbrev XAI_SHOPPING : Int := 1925949979966701568
abbrev XAI_EDUCATION : Int := 1925950405709631490
abbrev XAI_CAREER : Int := 1925950361245786112
abbrev XAI_CARS : Int := 1925950007624028160
abbrev XAI_MOTORCYCLES : Int := 1925950100397793280
abbrev XAI_RELATIONSHIPS : Int := 1925950276835454977
abbrev XAI_FAMILY : Int := 1925954059338493952
abbrev XAI_MARRIAGE : Int := 1925953930002907137
abbrev XAI_PARENTING : Int := 1925954095342338048
abbrev XAI_PODCASTS : Int := 1925950433807175680
abbrev XAI_POP : Int := 1925952179791151105
abbrev XAI_K_POP : Int := 1925952056088530944
abbrev XAI_COUNTRY_MUSIC : Int := 1925952353485602816
abbrev XAI_ELECTRONIC : Int := 1925952257893257217
abbrev XAI_J_POP : Int := 1925952123960709120
abbrev XAI_ROCK : Int := 1925952228818354177
abbrev XAI_PHOTOGRAPHY : Int := 1925954143472017408
abbrev XAI_DESIGN : Int := 1925954681496322048
abbrev XAI_SOFTWARE_DEVELOPMENT : Int := 1925953040130953216
abbrev XAI_ROBOTICS : Int := 1925953169307189248
abbrev XAI_SPACE : Int := 1925953141452718081
abbrev XAI_BIOTECH : Int := 1925953107038519296
abbrev XAI_ELECTRONICS : Int := 1925953073983139840
abbrev XAI_STOCKS : Int := 1925952876284727296
abbrev XAI_ENTREPRENEURSHIP : Int := 1925952916411564032
abbrev XAI_REAL_ESTATE : Int := 1925952947197784064
abbrev XAI_PERSONAL_FINANCE : Int := 1925952988486447104
abbrev XAI_CRIME : Int := 1925952744239620096
abbrev XAI_DATING : Int := 1925953884108824576
abbrev XAI_ELECTIONS : Int := 1925952820714332161
abbrev XAI_ESPORTS : Int := 1925950783448576000
abbrev XAI_HIP_HOP : Int := 1925952203962896384
abbrev XAI_JAZZ : Int := 1925952300213768192
abbrev XAI_CONCERTS : Int := 1925952145615974400
abbrev XAI_MENTAL_HEALTH : Int := 1925953421338726400
abbrev XAI_MOTO_GP : Int := 1925951732204335105
abbrev XAI_PREMIER_LEAGUE : Int := 1925951020036751361
abbrev XAI_SERIE_A : Int := 1925951109660577792
abbrev XAI_CHRISTIANITY : Int := 1925953452644978688
abbrev XAI_BUDDHISM : Int := 1925953574929842176
abbrev XAI_HINDUISM : Int := 1925953483758338048
abbrev XAI_ISLAM : Int := 1925953516834590721
abbrev XAI_JUDAISM : Int := 1925953757117865984
abbrev XAI_DIGITAL_ART : Int := 1925954197326831616
abbrev XAI_SCIENCE : Int := 1925949744683114496
abbrev XAI_TECHNOLOGY : Int := 1925949722688126976
abbrev XAI_BUSINESS_FINANCE_REAL : Int := 1925949659857530880
abbrev XAI_SPORTS_REAL : Int := 1925949452197478400
abbrev XAI_ATHLETICS : Int := 1925950838414942210

def table : List (Int × List Int) := [
  (SCIENCE_TECHNOLOGY, [
    XAI_SCIENCE, XAI_TECHNOLOGY, XAI_AI, XAI_SOFTWARE_DEVELOPMENT, XAI_ROBOTICS, XAI_SPACE,
    XAI_BIOTECH, XAI_ELECTRONICS]),
  (ENTERTAINMENT, [
    XAI_MOVIES_TV, XAI_STREAMING, XAI_MUSIC, XAI_DANCE, XAI_CELEBRITY, XAI_GAMING, XAI_ANIME]),
  (BUSINESS_FINANCE, [
    XAI_BUSINESS_FINANCE_REAL, XAI_CRYPTOCURRENCY, XAI_STOCKS, XAI_ENTREPRENEURSHIP,
    XAI_REAL_ESTATE, XAI_PERSONAL_FINANCE]),
  (SPORTS, [
    XAI_SPORTS_REAL, XAI_ATHLETICS, XAI_SOCCER, XAI_BUNDESLIGA, XAI_LA_LIGA, XAI_LIGUE1,
    XAI_UEFA_CL, XAI_UEFA_EL, XAI_UEFA_ECL, XAI_BASKETBALL, XAI_NBA, XAI_WNBA,
    XAI_AMERICAN_FOOTBALL, XAI_NCAA_FOOTBALL, XAI_NFL, XAI_BASEBALL, XAI_MLB, XAI_TENNIS,
    XAI_CRICKET, XAI_IPL, XAI_MMA, XAI_WWE, XAI_BOXING, XAI_GOLF, XAI_RACING, XAI_FORMULA1,
    XAI_NASCAR, XAI_ICE_HOCKEY, XAI_NHL, XAI_OLYMPICS, XAI_RUGBY, XAI_CYCLING, XAI_SKIING,
    XAI_SNOWBOARDING, XAI_ESPORTS, XAI_MOTO_GP, XAI_PREMIER_LEAGUE, XAI_SERIE_A]),
  (XAI_POLITICS, [XAI_POLITICS]),
  (XAI_AI, [XAI_AI]),
  (XAI_GAMING, [XAI_GAMING]),
  (XAI_CRYPTOCURRENCY, [XAI_CRYPTOCURRENCY]),
  (XAI_US_IRAN_WAR, [XAI_US_IRAN_WAR]),
  (XAI_NEWS, [XAI_NEWS, XAI_NATURAL_DISASTERS]),
  (XAI_MOVIES_TV, [XAI_MOVIES_TV, XAI_STREAMING]),
  (XAI_MUSIC, [XAI_MUSIC]),
  (XAI_DANCE, [XAI_DANCE]),
  (XAI_CELEBRITY, [XAI_CELEBRITY]),
  (XAI_ANIME, [XAI_ANIME]),
  (XAI_SOCCER, [
    XAI_SOCCER, XAI_BUNDESLIGA, XAI_LA_LIGA, XAI_LIGUE1, XAI_UEFA_CL, XAI_UEFA_EL, XAI_UEFA_ECL]),
  (XAI_BASKETBALL, [XAI_BASKETBALL, XAI_NBA, XAI_WNBA]),
  (XAI_AMERICAN_FOOTBALL, [XAI_AMERICAN_FOOTBALL, XAI_NCAA_FOOTBALL, XAI_NFL]),
  (XAI_BASEBALL, [XAI_BASEBALL, XAI_MLB]),
  (XAI_TENNIS, [XAI_TENNIS]),
  (XAI_CRICKET, [XAI_CRICKET, XAI_IPL]),
  (XAI_MMA, [XAI_MMA, XAI_WWE]),
  (XAI_BOXING, [XAI_BOXING]),
  (XAI_GOLF, [XAI_GOLF]),
  (XAI_RACING, [XAI_RACING, XAI_FORMULA1, XAI_NASCAR]),
  (XAI_ICE_HOCKEY, [XAI_ICE_HOCKEY, XAI_NHL]),
  (XAI_OLYMPICS, [XAI_OLYMPICS]),
  (XAI_RUGBY, [XAI_RUGBY]),
  (XAI_CYCLING, [XAI_CYCLING]),
  (XAI_SKIING, [XAI_SKIING, XAI_SNOWBOARDING]),
  (XAI_HEALTH_FITNESS, [XAI_HEALTH_FITNESS, XAI_NUTRITION, XAI_WORKOUTS]),
  (XAI_TRAVEL, [XAI_TRAVEL, XAI_AVIATION]),
  (XAI_FOOD, [
    XAI_FOOD, XAI_COOKING, XAI_BAKING, XAI_RESTAURANTS, XAI_DRINKS]),
  (XAI_MEMES, [XAI_MEMES]),
  (XAI_BEAUTY, [XAI_BEAUTY]),
  (XAI_FASHION, [XAI_FASHION]),
  (XAI_NATURE_OUTDOORS, [XAI_NATURE_OUTDOORS]),
  (XAI_PETS, [XAI_PETS, XAI_CATS, XAI_DOGS]),
  (XAI_HOME_GARDEN, [XAI_HOME_GARDEN]),
  (XAI_ART, [XAI_ART]),
  (XAI_RELIGION, [XAI_RELIGION]),
  (XAI_SHOPPING, [XAI_SHOPPING]),
  (XAI_EDUCATION, [XAI_EDUCATION]),
  (XAI_CAREER, [XAI_CAREER]),
  (XAI_CARS, [XAI_CARS]),
  (XAI_MOTORCYCLES, [XAI_MOTORCYCLES]),
  (XAI_RELATIONSHIPS, [XAI_RELATIONSHIPS]),
  (XAI_FAMILY, [XAI_FAMILY, XAI_MARRIAGE, XAI_PARENTING]),
  (XAI_PODCASTS, [XAI_PODCASTS]),
  (XAI_POP, [XAI_POP]),
  (XAI_K_POP, [XAI_K_POP]),
  (XAI_COUNTRY_MUSIC, [XAI_COUNTRY_MUSIC]),
  (XAI_ELECTRONIC, [XAI_ELECTRONIC]),
  (XAI_J_POP, [XAI_J_POP]),
  (XAI_ROCK, [XAI_ROCK]),
  (XAI_PHOTOGRAPHY, [XAI_PHOTOGRAPHY]),
  (XAI_DESIGN, [XAI_DESIGN]),
  (XAI_SOFTWARE_DEVELOPMENT, [XAI_SOFTWARE_DEVELOPMENT]),
  (XAI_ROBOTICS, [XAI_ROBOTICS]),
  (XAI_SPACE, [XAI_SPACE]),
  (XAI_BIOTECH, [XAI_BIOTECH]),
  (XAI_ELECTRONICS, [XAI_ELECTRONICS]),
  (XAI_STOCKS, [XAI_STOCKS]),
  (XAI_ENTREPRENEURSHIP, [XAI_ENTREPRENEURSHIP]),
  (XAI_REAL_ESTATE, [XAI_REAL_ESTATE]),
  (XAI_PERSONAL_FINANCE, [XAI_PERSONAL_FINANCE]),
  (XAI_CRIME, [XAI_CRIME]),
  (XAI_DATING, [XAI_DATING]),
  (XAI_ELECTIONS, [XAI_ELECTIONS]),
  (XAI_ESPORTS, [XAI_ESPORTS]),
  (XAI_HIP_HOP, [XAI_HIP_HOP]),
  (XAI_JAZZ, [XAI_JAZZ]),
  (XAI_CONCERTS, [XAI_CONCERTS]),
  (XAI_MENTAL_HEALTH, [XAI_MENTAL_HEALTH]),
  (XAI_MOTO_GP, [XAI_MOTO_GP]),
  (XAI_PREMIER_LEAGUE, [XAI_PREMIER_LEAGUE]),
  (XAI_SERIE_A, [XAI_SERIE_A]),
  (XAI_CHRISTIANITY, [XAI_CHRISTIANITY]),
  (XAI_BUDDHISM, [XAI_BUDDHISM]),
  (XAI_HINDUISM, [XAI_HINDUISM]),
  (XAI_ISLAM, [XAI_ISLAM]),
  (XAI_JUDAISM, [XAI_JUDAISM]),
  (XAI_DIGITAL_ART, [XAI_DIGITAL_ART]),
  (XAI_SCIENCE, [XAI_SCIENCE]),
  (XAI_TECHNOLOGY, [XAI_TECHNOLOGY]),
  (XAI_BUSINESS_FINANCE_REAL, [XAI_BUSINESS_FINANCE_REAL]),
  (XAI_SPORTS_REAL, [XAI_SPORTS_REAL]),
  (XAI_ATHLETICS, [XAI_ATHLETICS]),
  (XAI_STREAMING, [XAI_STREAMING]),
  (XAI_STOCKS_ECONOMY, [XAI_STOCKS_ECONOMY])]

def production : List Int := [
  SCIENCE_TECHNOLOGY, ENTERTAINMENT, BUSINESS_FINANCE, SPORTS, XAI_POLITICS, XAI_AI, XAI_GAMING,
  XAI_CRYPTOCURRENCY, XAI_US_IRAN_WAR, XAI_NEWS, XAI_MOVIES_TV, XAI_MUSIC, XAI_DANCE,
  XAI_CELEBRITY, XAI_ANIME, XAI_SOCCER, XAI_BASKETBALL, XAI_AMERICAN_FOOTBALL, XAI_BASEBALL,
  XAI_TENNIS, XAI_CRICKET, XAI_MMA, XAI_BOXING, XAI_GOLF, XAI_RACING, XAI_ICE_HOCKEY,
  XAI_OLYMPICS, XAI_RUGBY, XAI_CYCLING, XAI_SKIING, XAI_HEALTH_FITNESS, XAI_TRAVEL, XAI_FOOD,
  XAI_MEMES, XAI_BEAUTY, XAI_FASHION, XAI_NATURE_OUTDOORS, XAI_PETS, XAI_HOME_GARDEN, XAI_ART,
  XAI_RELIGION, XAI_SHOPPING, XAI_EDUCATION, XAI_CAREER, XAI_CARS, XAI_MOTORCYCLES,
  XAI_RELATIONSHIPS, XAI_FAMILY, XAI_PODCASTS, XAI_POP, XAI_K_POP, XAI_COUNTRY_MUSIC,
  XAI_ELECTRONIC, XAI_J_POP, XAI_ROCK, XAI_PHOTOGRAPHY, XAI_DESIGN, XAI_SOFTWARE_DEVELOPMENT,
  XAI_ROBOTICS, XAI_SPACE, XAI_BIOTECH, XAI_ELECTRONICS, XAI_STOCKS, XAI_ENTREPRENEURSHIP,
  XAI_REAL_ESTATE, XAI_PERSONAL_FINANCE, XAI_CRIME, XAI_DATING, XAI_ELECTIONS, XAI_ESPORTS,
  XAI_HIP_HOP, XAI_JAZZ, XAI_CONCERTS, XAI_MENTAL_HEALTH, XAI_MOTO_GP, XAI_PREMIER_LEAGUE,
  XAI_SERIE_A, XAI_CHRISTIANITY, XAI_BUDDHISM, XAI_HINDUISM, XAI_ISLAM, XAI_JUDAISM,
  XAI_DIGITAL_ART, XAI_STOCKS_ECONOMY]

def parents : List (Int × List Int) := [
  (XAI_MUSIC, [
    XAI_POP, XAI_K_POP, XAI_COUNTRY_MUSIC, XAI_ELECTRONIC, XAI_J_POP, XAI_ROCK, XAI_HIP_HOP,
    XAI_JAZZ, XAI_CONCERTS]),
  (XAI_ART, [
    XAI_DESIGN, XAI_DIGITAL_ART, XAI_PHOTOGRAPHY]),
  (XAI_NEWS, [
    XAI_NATURAL_DISASTERS, XAI_CRIME]),
  (XAI_FOOD, [
    XAI_COOKING, XAI_BAKING, XAI_RESTAURANTS, XAI_DRINKS]),
  (XAI_TRAVEL, [
    XAI_AVIATION]),
  (XAI_PETS, [
    XAI_CATS, XAI_DOGS]),
  (XAI_RELIGION, [
    XAI_CHRISTIANITY, XAI_BUDDHISM, XAI_HINDUISM, XAI_ISLAM, XAI_JUDAISM]),
  (XAI_HEALTH_FITNESS, [
    XAI_NUTRITION, XAI_WORKOUTS, XAI_MENTAL_HEALTH]),
  (XAI_RELATIONSHIPS, [
    XAI_DATING, XAI_MARRIAGE]),
  (XAI_FAMILY, [
    XAI_PARENTING]),
  (XAI_POLITICS, [
    XAI_ELECTIONS]),
  (XAI_BUSINESS_FINANCE_REAL, [
    XAI_CRYPTOCURRENCY, XAI_STOCKS, XAI_ENTREPRENEURSHIP, XAI_REAL_ESTATE, XAI_PERSONAL_FINANCE]),
  (XAI_TECHNOLOGY, [
    XAI_AI, XAI_SOFTWARE_DEVELOPMENT, XAI_ROBOTICS, XAI_ELECTRONICS]),
  (XAI_SCIENCE, [
    XAI_BIOTECH, XAI_SPACE]),
  (XAI_SOCCER, [
    XAI_BUNDESLIGA, XAI_LA_LIGA, XAI_LIGUE1, XAI_UEFA_CL, XAI_UEFA_EL, XAI_UEFA_ECL,
    XAI_PREMIER_LEAGUE, XAI_SERIE_A]),
  (XAI_BASKETBALL, [
    XAI_NBA, XAI_WNBA]),
  (XAI_AMERICAN_FOOTBALL, [
    XAI_NCAA_FOOTBALL, XAI_NFL]),
  (XAI_BASEBALL, [
    XAI_MLB]),
  (XAI_CRICKET, [
    XAI_IPL]),
  (XAI_ICE_HOCKEY, [
    XAI_NHL]),
  (XAI_RACING, [
    XAI_FORMULA1, XAI_NASCAR, XAI_MOTO_GP]),
  (XAI_GAMING, [
    XAI_ESPORTS]),
  (XAI_CARS, [
    XAI_MOTORCYCLES]),
  (XAI_MOVIES_TV, [
    XAI_STREAMING]),
  (XAI_SPORTS_REAL, [
    XAI_AMERICAN_FOOTBALL, XAI_ATHLETICS, XAI_BASEBALL, XAI_BASKETBALL, XAI_BOXING, XAI_CRICKET,
    XAI_CYCLING, XAI_GOLF, XAI_ICE_HOCKEY, XAI_MMA, XAI_OLYMPICS, XAI_RACING, XAI_RUGBY,
    XAI_SKIING, XAI_SNOWBOARDING, XAI_SOCCER, XAI_TENNIS, XAI_WWE])]
end Topic

-- TopicIdExpansion. `none` means a topic outside the match.
def categoryIds (t : Int) : Option (List Int) := Topic.table.lookup t
def expandOne (t : Int) : List Int := (categoryIds t).getD [t]
def expand (ts : List Int) : List Int := ts.flatMap expandOne
def allProduction : List Int := expand Topic.production
def supertopic (t : Int) : Int :=
  ((Topic.parents.find? (·.2.contains t)).map (·.1)).getD t
def expandSupertopic (t : Int) : List Int := expandOne (supertopic t)

def topicMatch (q : Query) (c : Cand) : Bool :=
  if q.isBulkTopic then
    match c.topics with
    | some (t :: ts) =>
      !(t :: ts).all fun i => allProduction.contains i && !(expand q.topics).contains i
    | _ => true
  else
    let exp := c.topics.getD []
    let raw := c.rawTopics.getD []
    q.topics.any fun t =>
      exp.any (expandOne t).contains ||
        (raw.any (expandOne t).contains && exp.any (expandSupertopic t).contains)

def topicAllowed (q : Query) (c : Cand) : Bool :=
  match c.topics with
  | some (t :: ts) => !(t :: ts).any (expand q.excludedTopics ++ q.excludedTopics).contains
  | _ => false

def topicIdsFilter : PostFilter where
  name := "TopicIdsFilter"
  enable q := q.isTopic || q.hasExcluded
  run q xs :=
    let a := if q.isTopic then partition (topicMatch q) xs else (xs, [])
    if q.hasExcluded then
      let b := partition (topicAllowed q) a.1
      (b.1, a.2 ++ b.2)
    else a

-- TopicFilteringOverrideMap::resolve, after parsing.
def resolveOverride (overrides : Int → Option α) (topics : List Int) (fallback : α) : α :=
  (topics.findSome? overrides).getD fallback

/-! ## Duplicate removal: drop_duplicates_filter.rs, retweet_deduplication_filter.rs -/

def sameKey (key : Cand → UInt64) (x k : Cand) : Bool := key k == key x

-- A repeated key gives its retrieval sources to the first holder.
def absorb (key : Cand → UInt64) (x : Cand) : List Cand → List Cand
  | [] => []
  | k :: ks => if sameKey key x k then {k with sources := k.sources ++ x.sources} :: ks
      else k :: absorb key x ks

def dedupLoop (key : Cand → UInt64) : List Cand → List Cand → List Cand → List Cand × List Cand
  | kept, gone, [] => (kept, gone)
  | kept, gone, x :: xs =>
    if kept.any (sameKey key x) then
      dedupLoop key (absorb key x kept) (gone ++ [{x with sources := []}]) xs
    else dedupLoop key (kept ++ [x]) gone xs

def deduplicate (key : Cand → UInt64) (xs : List Cand) := dedupLoop key [] [] xs

def dropDuplicatesFilter : PostFilter where
  name := "DropDuplicatesFilter"
  run _ := deduplicate Cand.id

def retweetDeduplicationFilter : PostFilter where
  name := "RetweetDeduplicationFilter"
  run _ := deduplicate Cand.original

/-! ## Gates before scoring -/

def isZeroFavOnly (c : Cand) : Bool :=
  c.served == some .zeroFav && c.sources.all (· == .zeroFav)

-- Control and unbucketed authors differ only in metrics.
def zeroFavCodivertFilter : PostFilter :=
  gate "ZeroFavCodivertFilter" (·.p.viewerZeroFavCodivertIsTreatment)
    fun q c => !isZeroFavOnly c || q.x.authorTreatment c.author

def coreDataHydrationFilter : PostFilter :=
  gate "CoreDataHydrationFilter" (fun _ => true) fun _ c => c.author != 0

def oonSoftNsfw (c : Cand) : Bool := c.inNetwork == some false && c.softNsfw == some true

def secs (n : Nat) : Nat := n * 1000000000

def newUserSoftNsfwFilter : PostFilter :=
  gate "NewUserSoftNsfwFilter"
    (fun q => q.requestType == .forYou && !q.isTopic && q.p.enableNewUserSoftNsfwFilter &&
      (q.x.accountAge q.user).any (· < secs q.p.newUserSoftNsfwFilterMaxAccountAgeSecs) &&
      (q.p.newUserSoftNsfwFilterMaxScoringSeqLength == 0 ||
        (if q.hasSequence then q.sequenceLength else none).all
          (· < q.p.newUserSoftNsfwFilterMaxScoringSeqLength)))
    fun _ c => !oonSoftNsfw c

def nonNsfwConsumerSoftNsfwFilter : PostFilter :=
  gate "NonNsfwConsumerSoftNsfwFilter"
    (fun q => q.p.enableNonNsfwConsumerSoftNsfwFilter && q.requestType == .forYou && !q.isTopic &&
      !(q.nsfwLevel == some .some || q.nsfwLevel == some .heavy))
    fun _ c => !oonSoftNsfw c

def maxPostAgeSecs : Nat := 48 * 60 * 60

def freshEnough (q : Query) (c : Cand) : Bool :=
  (q.x.created c.id).any fun t => t ≤ q.x.now && q.x.now - t ≤ secs maxPostAgeSecs

def ageFilter : PostFilter := gate "AgeFilter" (fun _ => true) freshEnough

def selfTweetFilter : PostFilter :=
  gate "SelfTweetFilter" (fun _ => true) fun q c => c.author != q.user

def isPhoenixHome (c : Cand) : Bool := c.served == some .phoenix || c.served == some .cold

def networkKind (q : Query) (c : Cand) : Bool :=
  let isReply := c.replyTo.isSome
  let toRoot := c.conversation.isSome && c.replyTo == c.conversation
  let replyDropped := isReply && !(q.p.enablePhoenixOonReplies && isPhoenixHome c &&
    (!q.p.phoenixOonRepliesRootOnly || toRoot))
  !((c.inNetwork == some false && (c.retweetOf.isSome || replyDropped)) ||
    (isReply && c.ancestors.isEmpty))

def oonRetweetReplyFilter : PostFilter :=
  gate "OONRetweetReplyFilter" (fun _ => true) networkKind

def oonNsfwSimclustersFilter : PostFilter :=
  gate "OONNsfwSimclustersFilter" (·.p.enableSimclustersSource) fun _ c =>
    !(c.served == some .simclusters && c.inNetwork == some false && c.nsfwAuthor == some true)

def subscribedOk (q : Query) (c : Cand) : Bool :=
  c.subscription.all (q.subscribed.map Int64.toUInt64).contains

def ineligibleSubscriptionFilter : PostFilter :=
  gate "IneligibleSubscriptionFilter" (fun _ => true) subscribedOk

-- related_post_ids_iter: this post, the post it reposts, the post it answers.
def related (c : Cand) : List UInt64 := c.id :: (c.retweetOf.toList ++ c.replyTo.toList)

def crossAccountExempt (q : Query) (c : Cand) : Bool :=
  c.inNetwork == some true &&
    (q.p.crossAccountSeenInNetworkExemption == "all" ||
      (q.p.crossAccountSeenInNetworkExemption == "original_posts" && c.retweetOf.isNone))

def unseen (q : Query) (c : Cand) : Bool :=
  !(related c).any fun i => q.seenIds.contains i || q.ownBloom.any (· i) ||
    (!crossAccountExempt q c && q.crossBloom.any (· i))

def previouslySeenPostsFilter : PostFilter :=
  gate "PreviouslySeenPostsFilter" (fun _ => true) unseen

def notImpressed (q : Query) (c : Cand) : Bool := !(related c).any q.impressed.contains

-- The early return for an empty list is the same function.
def previouslySeenPostsBackupFilter : PostFilter :=
  gate "PreviouslySeenPostsBackupFilter" (fun _ => true) notImpressed

def notServed (q : Query) (c : Cand) : Bool := !(related c).any q.servedIds.contains

def previouslyServedPostsFilter : PostFilter :=
  gate "PreviouslyServedPostsFilter"
    (fun q => q.p.enableServedFilterAllRequests ||
      (q.isBottom && q.context != .foregroundTruncate)) notServed

def mutedText (q : Query) (t : String) : Bool :=
  if q.x.usePrefilter q.mutedKeywords && !q.x.mayMatch q.mutedKeywords t then false
  else q.x.mutes q.mutedKeywords t

def viewerMutedKeywordFilter : PostFilter :=
  gate "ViewerMutedKeywordFilter" (fun _ => true) fun q c =>
    q.mutedKeywords.isEmpty || !mutedText q c.text

def socialOk (q : Query) (c : Cand) : Bool :=
  !(q.muted.contains c.author.toInt64 || q.blocked.contains c.author.toInt64 ||
    c.authorBlocksViewer.getD false || c.quotedBlocksViewer.getD false ||
    c.quotedUser.any (fun u => q.blocked.contains u.toInt64) ||
    c.retweetUser.any (fun u => q.blocked.contains u.toInt64))

def authorSocialgraphFilter : PostFilter :=
  gate "AuthorSocialgraphFilter" (fun _ => true) socialOk

def hasVideo (c : Cand) : Bool := c.minVideoMs.isSome || c.quotedMaxVideoMs.isSome

def videoFilter : PostFilter := gate "VideoFilter" (·.excludeVideos) fun _ c => !hasVideo c

/-! ## New-user engagement floor: new_user_min_engagement_filter.rs -/

inductive Metric where
  | fav | reply | repost | quote | engagement | view | report | notInterested
  deriving DecidableEq, Repr

inductive Mode where
  | count | perView | perFav
  deriving DecidableEq, Repr

inductive Cmp where
  | ge | gt | le | lt
  deriving DecidableEq, Repr

structure Cond where
  metric : Metric
  mode : Mode
  op : Cmp
  threshold : F64
  deriving DecidableEq, Repr

def Metric.parse : String → Option Metric
  | "fav" => some .fav | "reply" => some .reply | "repost" => some .repost
  | "quote" => some .quote | "engagement" => some .engagement | "view" => some .view
  | "report" => some .report | "not_interested" => some .notInterested | _ => none

def Mode.parse : String → Option Mode
  | "count" => some .count | "ratio" | "per_view" => some .perView
  | "per_fav" => some .perFav | _ => none

def Cmp.parse : String → Option Cmp
  | ">=" => some .ge | ">" => some .gt | "<=" => some .le | "<" => some .lt | _ => none

def Cmp.holds : Cmp → F64 → F64 → Bool
  | ge, v, t => t.le v
  | gt, v, t => t.lt v
  | le, v, t => v.le t
  | lt, v, t => v.lt t

def F64.finite : F64 → Bool
  | fin _ => true
  | _ => false

-- Condition::parse on the trimmed fields between colons.
def Cond.ofFields (x : Ext) : List String → Option Cond
  | [m, d, o, t] => do
    let metric ← Metric.parse m
    let mode ← Mode.parse d
    let op ← Cmp.parse o
    let threshold ← x.parseF64 t
    if threshold.finite then some {metric, mode, op, threshold} else none
  | _ => none

def Cond.parse (x : Ext) (s : String) : Option Cond :=
  Cond.ofFields x ((s.splitOn ":").map fun f => f.trimAscii.toString)

def conditions (q : Query) : List Cond :=
  if q.p.newUserMinEngagementFilterConditions.isEmpty then
    if q.p.newUserMinEngagementThreshold.finite then
      [{ metric := (Metric.parse q.p.newUserMinEngagementFilterMetric).getD .fav
         mode := if q.p.newUserMinEngagementFilterUseRatio then .perView else .count
         op := .ge, threshold := q.p.newUserMinEngagementThreshold }]
    else []
  else q.p.newUserMinEngagementFilterConditions.filterMap (Cond.parse q.x)

def rawMetric (c : Cand) : Metric → Option Int
  | .fav => c.favs
  | .reply => c.replies
  | .repost => c.reposts
  | .quote => c.quotes
  | .engagement => c.favs.map fun f =>
      f + c.replies.getD 0 + c.reposts.getD 0 + c.quotes.getD 0
  | .view => c.views.map Int.ofNat
  | .report => c.reports.map Int.ofNat
  | .notInterested => c.notInterested.map Int.ofNat

def satisfies (x : Ext) (c : Cand) (k : Cond) : Bool :=
  match rawMetric c k.metric with
  | none => true
  | some n => match k.mode with
    | .count => k.op.holds (x.ofInt n) k.threshold
    | .perView => if k.metric = .view then k.op.holds (x.ofInt n) k.threshold else
        match c.views with
        | none => true
        | some 0 => false
        | some v => k.op.holds (x.div (x.ofInt n) (x.ofInt v)) k.threshold
    | .perFav => if k.metric = .fav then k.op.holds (x.ofInt n) k.threshold else
        match c.favs with
        | none => true
        | some f => if f ≤ 0 then false
            else k.op.holds (x.div (x.ofInt n) (x.ofInt f)) k.threshold

def withinAccountAge (q : Query) : Bool :=
  (q.x.accountAge q.user).any (· < secs q.p.newUserMinEngagementFilterMaxAccountAgeSecs)

def withinResurrection (q : Query) : Bool :=
  q.resurrection.any fun t => 0 ≤ q.requestTimeMs - t &&
    q.requestTimeMs - t < (q.p.newUserMinEngagementFilterMaxResurrectionAgeSecs : Int) * 1000

def engagementOk (q : Query) (c : Cand) : Bool :=
  c.inNetwork != some false || (conditions q).all (satisfies q.x c)

def newUserMinEngagementFilter : PostFilter :=
  gate "NewUserMinEngagementFilter"
    (fun q => q.p.enableNewUserMinEngagementFilter && (withinAccountAge q || withinResurrection q))
    engagementOk

/-! ## Holdouts: inventory_holdout_filter.rs, fav_holdout_filter.rs -/

def rotl32 (v : UInt64) : UInt64 := (v <<< 32) ||| (v >>> 32)

def bucket (post viewer : UInt64) : UInt64 :=
  let z := post * 0x9E3779B97F4A7C15 + rotl32 viewer * 0xD1B54A32D192ED03 + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31)) % 100

def heldOut (post viewer : UInt64) (percent : Nat) : Bool :=
  (bucket post viewer).toNat < percent

def inventoryPercent (p : Params) (c : Cand) : Nat :=
  min 100 (if c.retweetOf.isSome then p.inventoryHoldoutRetweetsPercent
    else if c.replyTo.isSome then p.inventoryHoldoutRepliesPercent
    else p.inventoryHoldoutOriginalsPercent)

def inventoryHoldoutFilter : PostFilter :=
  gate "InventoryHoldoutFilter"
    (fun q => q.p.enableInventoryHoldout && (q.p.inventoryHoldoutOriginalsPercent > 0 ||
      q.p.inventoryHoldoutRepliesPercent > 0 || q.p.inventoryHoldoutRetweetsPercent > 0))
    fun q c => !heldOut c.original q.user (inventoryPercent q.p c)

def favSteps : List (Int × Nat) := [
  (10000, 15), (5000, 15), (3000, 15), (2000, 14), (1500, 13), (1000, 13), (750, 12),
  (500, 11), (300, 10), (200, 9), (150, 8), (100, 7), (75, 7), (50, 6), (30, 6), (20, 5),
  (15, 5), (10, 5), (7, 4), (5, 4), (3, 3), (2, 3), (1, 2)]

def favPercent (favs : Option Int) : Nat :=
  let f := favs.getD 0
  if f ≤ 1 then 0 else ((favSteps.find? (f > ·.1)).map (·.2)).getD 0

def favHoldoutFilter : PostFilter :=
  gate "FavHoldoutFilter" (·.p.enableFavHoldout)
    fun q c => !heldOut c.original q.user (favPercent c.favs)

/-! ## Served-type allocation: fair_share_ranking_filter.rs -/

def servedType (c : Cand) : Option Served := c.served.or c.sources.head?

def bump (k : Option Served) : List (Option Served × Nat) → List (Option Served × Nat)
  | [] => [(k, 1)]
  | e :: es => if e.1 = k then (k, e.2 + 1) :: es else e :: bump k es

-- group_by_served_type, keeping sizes. Groups appear in first-encounter order.
def tally (xs : List Cand) : List (Option Served × Nat) :=
  xs.foldl (fun g c => bump (servedType c) g) []

-- Largest remainder first, then the earlier group.
def insertRem (a : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [a]
  | b :: bs => if a.1 > b.1 || (a.1 == b.1 && a.2 ≤ b.2) then a :: b :: bs
      else b :: insertRem a bs

-- Groups in remainder order that can take one more, cut to the leftover slots.
def extras (ds : List Nat) (budget : Nat) : List Nat :=
  let n := ds.sum
  let order := (ds.zipIdx.map fun (d, i) => (d * budget % n, i)).foldr insertRem []
  let open_ := (order.map (·.2)).filter fun i => ds.getD i 0 * budget / n < ds.getD i 0
  open_.take (budget - (ds.map (· * budget / n)).sum)

-- fair_share_counts
def shares (ds : List Nat) (budget : Nat) : List Nat :=
  let n := ds.sum
  if n = 0 ∨ n ≤ budget then ds else
    let more := extras ds budget
    ds.zipIdx.map fun (d, i) => d * budget / n + if more.contains i then 1 else 0

def spend (k : Option Served) : List (Option Served × Nat) → Option (List (Option Served × Nat))
  | [] => none
  | e :: es => if e.1 = k then (if e.2 = 0 then none else some ((k, e.2 - 1) :: es))
      else (spend k es).map (e :: ·)

-- selection_mask as a walk: a candidate is selected while its group has slots left.
def walk : List (Option Served × Nat) → List Cand → List Cand × List Cand
  | _, [] => ([], [])
  | qs, c :: cs => match spend (servedType c) qs with
    | some qs' => let r := walk qs' cs; (c :: r.1, r.2)
    | none => let r := walk qs cs; (r.1, c :: r.2)

def quotas (budget : Nat) (xs : List Cand) : List (Option Served × Nat) :=
  let g := tally xs
  (g.map (·.1)).zip (shares (g.map (·.2)) budget)

def fairShare (budget : Nat) (xs : List Cand) : List Cand × List Cand :=
  walk (quotas budget xs) xs

def fairShareRankingFilter : PostFilter where
  name := "FairShareRankingFilter"
  enable q := q.p.enableFairShareRanking && !q.hasCached && q.hasSequence && !q.rankerKilled
  run q := fairShare q.p.phoenixScoresResultSize

/-! ## Gates after selection -/

-- vf_filter.rs should_drop_action
def Action.drops : Action → Bool
  | allow | interstitial | avoid | downrank => false
  | drop | tombstone | notEvaluated => true

def visible (c : Cand) : Bool := !c.visibility.any Action.drops

def vfFilter : PostFilter := gate "VFFilter" (fun _ => true) fun _ => visible

def ancillaryVFFilter : PostFilter :=
  gate "AncillaryVFFilter" (fun _ => true) fun _ c => !c.dropAncillary.getD false

def ancestorVideoFilter : PostFilter :=
  gate "AncestorVideoFilter" (·.excludeVideos) fun _ c => c.ancestorVideo != some true

-- dedup_conversation_filter.rs get_conversation_id
def conversationId (c : Cand) : UInt64 := c.ancestors.min?.getD c.original

def convoScore (c : Cand) : F64 := c.score.getD (.fin 0)

-- A strictly better score takes over the slot of the current holder.
def challenge (x : Cand) : List Cand → Option (List Cand × Cand)
  | [] => none
  | k :: ks => if conversationId k = conversationId x then
      some (if (convoScore k).lt (convoScore x) then (x :: ks, k) else (k :: ks, x))
      else (challenge x ks).map fun r => (k :: r.1, r.2)

def convoLoop : List Cand → List Cand → List Cand → List Cand × List Cand
  | kept, gone, [] => (kept, gone)
  | kept, gone, x :: xs => match challenge x kept with
    | some (kept', loser) => convoLoop kept' (gone ++ [loser]) xs
    | none => convoLoop (kept ++ [x]) gone xs

def dedupConversationFilter : PostFilter where
  name := "DedupConversationFilter"
  run _ xs := convoLoop [] [] xs

/-! ## Video carousel: video_carousel_filter.rs, util/video_carousel.rs -/

def carouselEnabled (q : Query) : Bool :=
  q.requestType == .forYou && q.p.enableVideoCarousel && !q.carouselHidden && !q.isBottom &&
    q.carouselEligible

def hashes (c : Cand) : List String := c.md5.getD []

def allowedSource (q : Query) (c : Cand) : Bool :=
  let moe := q.p.enableVideoCarouselMoeOnly && !q.x.sidEnabled
  let pop := q.p.enableVideoCarouselPopularOnly
  !(moe || pop) || c.sources.any fun s =>
    (s == .moe && moe) || (s == .popularVideo && pop)

def brandOk (q : Query) (c : Cand) : Bool :=
  match c.brand with
  | some .high => !q.p.enableVideoCarouselHighRiskFilter
  | some .medium => !q.p.enableVideoCarouselMediumRiskFilter
  | some _ => true
  | none => !q.p.enableVideoCarouselHighRiskFilter && !q.p.enableVideoCarouselMediumRiskFilter

def carouselPoolOk (q : Query) (c : Cand) : Bool :=
  allowedSource q c && !(q.seenVideos.contains c.id || q.seenVideos.contains c.original) &&
    brandOk q c && !c.labels.any q.x.excludedLabels.contains

def carouselShape (c : Cand) : Bool :=
  c.hasVideo == some true && c.mediaCount.all (· ≤ 1) && c.replyTo.isNone &&
    c.openScore.isSome && c.aspect.any (F64.lt · (.fin 1))

def semanticPrefix (levels : Nat) (c : Cand) : Option (List Int) :=
  (c.semanticIds.filter fun s => levels ≤ s.length && 0 < levels).map (·.take levels)

-- The checks in take_distinct against the videos already picked and the posts above.
def distinctFrom (q : Query) (above picked : List Cand) (v : Cand) : Bool :=
  !(v.mediaId.any (fun m => (above ++ picked).any (·.mediaId == some m))) &&
  !(hashes v).any (fun h => (above ++ picked).any (hashes · |>.contains h)) &&
  !(q.p.enableVideoCarouselAuthorDedupe && picked.any (·.originalAuthor == v.originalAuthor)) &&
  !((semanticPrefix q.p.videoCarouselSemanticIdDedupeLevels v).any fun s =>
    picked.any (semanticPrefix q.p.videoCarouselSemanticIdDedupeLevels · == some s)) &&
  !(q.p.enableVideoCarouselEmbeddingDedupe && q.x.embeds v && v.quoted.isNone &&
    picked.any fun w => q.x.embeds w && w.quoted.isNone && q.x.similar w v)

def takeDistinct (q : Query) (above : List Cand) : List Cand → List Cand → List Cand
  | picked, [] => picked
  | picked, v :: vs => if picked.length = 5 then picked
      else if distinctFrom q above picked v then takeDistinct q above (picked ++ [v]) vs
      else takeDistinct q above picked vs

def selectVideos (q : Query) (above pool : List Cand) : List Cand :=
  let r := takeDistinct q above [] (q.x.rankVideos (pool.filter carouselShape))
  if r.length < 3 then [] else r

def resultSize : Nat := 35

def carouselParts (q : Query) (xs : List Cand) : List Cand × List Cand × List Cand :=
  let extra := xs.filter (·.carouselExtra)
  let kept := xs.filter (!·.carouselExtra)
  let start := if q.p.enableVideoCarouselTakeFromFeed then q.p.videoCarouselPosition - 1
    else resultSize
  (extra, kept, selectVideos q (kept.take start) ((kept.drop start ++ extra).filter (carouselPoolOk q)))

-- What the filter writes to query.video_carousel.
def carousel (q : Query) (xs : List Cand) : List Cand := (carouselParts q xs).2.2

def showsVideo (vs : List Cand) (c : Cand) : Bool :=
  vs.any fun v => v.id == c.id || v.mediaId.any (fun m => c.mediaId == some m) ||
    (hashes v).any (hashes c).contains

def videoCarouselFilter : PostFilter where
  name := "VideoCarouselFilter"
  enable := carouselEnabled
  run q xs :=
    let (extra, kept, vs) := carouselParts q xs
    if q.p.enableVideoCarouselTakeFromFeed then
      (kept.filter (!showsVideo vs ·), extra ++ kept.filter (showsVideo vs))
    else (kept, extra)

/-! ## Following and seed paths -/

-- following_retweet_deduplication_filter.rs. Second argument starts as the native IDs.
def retweetIds : List UInt64 → List Cand → List UInt64
  | _, [] => []
  | seen, r :: rs => match r.retweetOf with
    | none => retweetIds seen rs
    | some s => if seen.contains r.id || seen.contains s then retweetIds seen rs
        else r.id :: retweetIds (r.id :: s :: seen) rs

def nativeIds (xs : List Cand) : List UInt64 := (xs.filter (·.retweetOf.isNone)).map (·.id)

def followingRetweetDeduplicationFilter : PostFilter where
  name := "FollowingRetweetDeduplicationFilter"
  run _ xs := partition (fun c =>
    (nativeIds xs ++ retweetIds (nativeIds xs) xs).contains c.id) xs

def followingViewerMutedKeywordFilter : PostFilter :=
  gate "FollowingViewerMutedKeywordFilter" (fun _ => true) fun q c =>
    q.mutedKeywords.isEmpty ||
      !((c.text :: (c.quotedText.toList ++ c.ancestorTexts)).filter (· != "")).any (mutedText q)

def replyChainOk (q : Query) (c : Cand) : Bool :=
  c.replyTo.isNone || c.ancestorUsers.isEmpty || c.author == 0 ||
    (c.ancestorUsers.find? (· != c.author)).all
      (q.user :: q.followed.map Int64.toUInt64).contains

def selfReplyChainFilter : PostFilter :=
  gate "SelfReplyChainFilter" (fun _ => true) replyChainOk

def resultSizeFilter : PostFilter where
  name := "ResultSizeFilter"
  run q xs := (xs.take q.p.phoenixScoresResultSize, xs.drop q.p.phoenixScoresResultSize)

-- popular_topics_author_dedup_filter.rs. No module declares this file.
def topicAuthorLoop : List UInt64 → List Cand → List Cand × List Cand
  | _, [] => ([], [])
  | seen, c :: cs =>
    if c.served != some .popularTopics || c.author == 0 then
      let r := topicAuthorLoop seen cs; (c :: r.1, r.2)
    else if seen.contains c.author then let r := topicAuthorLoop seen cs; (r.1, c :: r.2)
    else let r := topicAuthorLoop (c.author :: seen) cs; (c :: r.1, r.2)

def popularTopicsAuthorDedupFilter : PostFilter where
  name := "PopularTopicsAuthorDedupFilter"
  run _ := topicAuthorLoop []

/-! ## Filters on the assembled feed -/

def Item.isAd : Item → Bool
  | ad _ => true
  | _ => false

def Item.post? : Item → Option FPost
  | post p => some p
  | _ => none

def organicAuthors (xs : List Item) : List UInt64 :=
  (xs.filterMap Item.post?).flatMap fun p =>
    (p.author :: p.retweetUser :: p.ancestorUsers).filter (· > 0)

def adAuthorFresh (authors : List UInt64) : Item → Bool
  | .ad a => a.author < 0 || !authors.contains a.author.toUInt64
  | _ => true

def organicSameAuthorAdFilter : FeedFilter where
  name := "OrganicSameAuthorAdFilter"
  enable q := q.p.enableOrganicSameAuthorAdFilter
  run _ xs := partition (adAuthorFresh (organicAuthors xs)) xs

def notPushed (q : Query) : Item → Bool
  | .post p => p.id != q.pushToHome.getD 0xFFFFFFFFFFFFFFFF &&
      p.retweetOf != q.pushToHome.getD 0xFFFFFFFFFFFFFFFF
  | _ => true

def pushToHomeDedupFilter : FeedFilter :=
  gate "PushToHomeDedupFilter" (·.pushToHome.isSome) notPushed

-- util/conversation_grouping.rs
def FPost.isReply (p : FPost) : Bool := p.replyTo != 0 && !p.ancestors.isEmpty
def FPost.root (p : FPost) : UInt64 := p.ancestors.min?.getD 0

def replyPosts (xs : List Item) : List FPost := (xs.filterMap Item.post?).filter FPost.isReply

def focalOf (rs : List FPost) (root : UInt64) : UInt64 :=
  (((rs.filter (·.root == root)).map (·.id)).max?).getD 0

def focals (rs : List FPost) : List UInt64 := rs.map fun r => focalOf rs r.root

def moduleDrops (rs : List FPost) : List UInt64 :=
  ((rs.map (·.id)) ++ (focals rs).flatMap fun f =>
    ((rs.reverse.find? (·.id == f)).map (·.ancestors)).getD []).filter
      (!(focals rs).contains ·)

def moduleRetweets (xs : List Item) : List UInt64 :=
  let rs := replyPosts xs
  ((xs.filterMap Item.post?).filter fun p =>
    p.retweetOf != 0 && (moduleDrops rs ++ focals rs).contains p.retweetOf).map (·.id)

def inModule (xs : List Item) : Item → Bool
  | .post p => (focals (replyPosts xs)).contains p.id ||
      !(moduleDrops (replyPosts xs) ++ moduleRetweets xs).contains p.id
  | _ => true

def invalidConversationModuleFilter : FeedFilter where
  name := "InvalidConversationModuleFilter"
  run _ xs := partition (inModule xs) xs

/-! ## Ads next to already served posts: ad_adjacent_served_filter.rs -/

-- ads/util.rs, one neighbour at a time.
def FPost.avoid (p : FPost) : Bool := p.verdict == .medium || p.verdict == .high

def lowRiskBlocks (a : Ad) (p : FPost) : Bool :=
  (a.risk == .low || a.risk == .ias) &&
    (p.verdict == .low || (a.risk == .ias && !p.sfa.all fun s => F64.le (.fin 1) s))

def handleBlocks (a : Ad) (p : FPost) : Bool :=
  (p.author :: p.retweetUser :: p.quotedUser :: p.ancestorUsers).any fun u =>
    u != 0 && a.handles.contains u.toInt64

def neighbourOk (q : Query) (a : Ad) (p : FPost) : Bool :=
  !q.servedIds.contains p.id && !p.avoid && !lowRiskBlocks a p && !handleBlocks a p &&
    !q.x.adKeyword a p

def servedPost (q : Query) : Item → Bool
  | .post p => q.servedIds.contains p.id
  | _ => false

inductive Side where
  | above | below
  deriving DecidableEq, Repr

-- A feed split at one ad. `up` runs away from the ad, nearest item first.
structure Zipper where
  up : List Item
  ad : Ad
  down : List Item

def Zipper.items (z : Zipper) : List Item := z.up.reverse ++ .ad z.ad :: z.down

-- first_served_adjacency
def findServed (q : Query) : List Item → List Item → Option (Zipper × Side)
  | _, [] => none
  | up, x :: xs => match x with
    | .ad a =>
      if up.head?.any (servedPost q) then some (⟨up, a, xs⟩, .above)
      else if xs.head?.any (servedPost q) then some (⟨up, a, xs⟩, .below)
      else findServed q (x :: up) xs
    | _ => findServed q (x :: up) xs

-- One direction of find_swap_in_candidate. `prev` is next to the ad and is never picked.
def pick (ok : FPost → Bool) : Item → List Item → Option (FPost × List Item)
  | _, [] => none
  | prev, x :: xs =>
    let next := match x with
      | .post p => if !prev.isAd && !xs.head?.any Item.isAd && ok p then some (p, xs) else none
      | _ => none
    match next with
    | some r => some r
    | none => (pick ok x xs).map fun r => (r.1, x :: r.2)

def pickBeyond (ok : FPost → Bool) : List Item → Option (FPost × List Item)
  | [] => none
  | x :: xs => (pick ok x xs).map fun r => (r.1, x :: r.2)

-- One iteration: move in the nearest eligible post, or drop the ad.
def settleStep (q : Query) (xs : List Item) : Option (List Item × Option Ad) :=
  (findServed q [] xs).map fun (z, side) =>
    let ok := neighbourOk q z.ad
    let left := (pickBeyond ok z.up).map fun r => (r.1, {z with up := r.2})
    let right := (pickBeyond ok z.down).map fun r => (r.1, {z with down := r.2})
    match side, (match side with | .above => left.or right | .below => right.or left) with
    | .above, some (p, w) => ({w with up := .post p :: w.up}.items, none)
    | .below, some (p, w) => ({w with down := .post p :: w.down}.items, none)
    | _, none => (z.up.reverse ++ z.down, some z.ad)

def settle (q : Query) : Nat → List Item → List Item × List Item
  | 0, xs => (xs, [])
  | n + 1, xs => match settleStep q xs with
    | none => (xs, [])
    | some (ys, none) => settle q n ys
    | some (ys, some a) => let r := settle q n ys; (r.1, .ad a :: r.2)

def trimAds (xs : List Item) : List Item × List Item :=
  let back := xs.reverse.takeWhile Item.isAd
  let rest := (xs.reverse.dropWhile Item.isAd).reverse
  (rest.dropWhile Item.isAd, back ++ rest.takeWhile Item.isAd)

def adAdjacent (q : Query) (xs : List Item) : List Item × List Item :=
  if q.servedIds.isEmpty then (xs, []) else
    let r := settle q (2 * xs.length) xs
    if r.2.isEmpty then r else let t := trimAds r.1; (t.1, r.2 ++ t.2)

def adAdjacentServedFilter : FeedFilter where
  name := "AdAdjacentServedFilter"
  enable q := q.p.enableAdAdjacentServedFilter && !q.isBottom &&
    !(q.context == .pullToRefresh || q.context == .launch || q.context == .signup ||
      q.context == .foregroundTruncate || q.context == .gap)
  run := adAdjacent

/-! ## Published orders -/

-- phoenix_candidate_pipeline.rs. For You, Ranked Following and Scored Posts share it.
def phoenixPre : List PostFilter := [
  dropDuplicatesFilter, zeroFavCodivertFilter, coreDataHydrationFilter, newUserSoftNsfwFilter,
  nonNsfwConsumerSoftNsfwFilter, ageFilter, selfTweetFilter, oonRetweetReplyFilter,
  oonNsfwSimclustersFilter, retweetDeduplicationFilter, ineligibleSubscriptionFilter,
  previouslySeenPostsFilter, previouslySeenPostsBackupFilter, previouslyServedPostsFilter,
  viewerMutedKeywordFilter, authorSocialgraphFilter, videoFilter, topicIdsFilter,
  newUserMinEngagementFilter, inventoryHoldoutFilter, favHoldoutFilter, fairShareRankingFilter]

def phoenixPost : List PostFilter := [
  vfFilter, ancillaryVFFilter, ancestorVideoFilter, dedupConversationFilter, videoCarouselFilter]

def forYouPre : List FeedFilter := [organicSameAuthorAdFilter, pushToHomeDedupFilter]
def forYouPost : List FeedFilter := [adAdjacentServedFilter]
def rankedFollowingPre : List FeedFilter := [organicSameAuthorAdFilter]
def rankedFollowingPost : List FeedFilter := []
def followingPre : List FeedFilter := [organicSameAuthorAdFilter, invalidConversationModuleFilter]
def followingPost : List FeedFilter := []

def reverseChronPre : List PostFilter := [
  followingRetweetDeduplicationFilter, followingViewerMutedKeywordFilter, selfReplyChainFilter]
def reverseChronPost : List PostFilter := [authorSocialgraphFilter, vfFilter, ancillaryVFFilter]

def phoenixScoresPre : List PostFilter := [coreDataHydrationFilter, fairShareRankingFilter]
def phoenixScoresPost : List PostFilter := [resultSizeFilter]

-- execute_stages between candidate hydration and the response. `mid` stands for
-- scoring, selection and post-selection hydration.
def execute (pre post : List (Filter Q C)) (size : Nat) (mid : List C → List C)
    (q : Q) (xs : List C) : List C :=
  (survivors post q (mid (survivors pre q xs))).take size

/-! ## Laws of the runner -/

theorem foldl_kept (fs : List (Filter Q C)) (q : Q) (k r : List C) :
    (fs.foldl (fun s f => let t := f.run q s.1; (t.1, s.2 ++ t.2)) (k, r)).1 =
    (fs.foldl (fun s f => let t := f.run q s.1; (t.1, s.2 ++ t.2)) (k, [])).1 := by
  induction fs generalizing k r with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (r := [] ++ _)]

@[simp] theorem survivors_nil (q : Q) (xs : List C) : survivors [] q xs = xs := rfl

theorem survivors_cons (f : Filter Q C) (fs : List (Filter Q C)) (q : Q) (xs : List C) :
    survivors (f :: fs) q xs = survivors fs q (if f.enable q then (f.run q xs).1 else xs) := by
  unfold survivors runFilters
  cases h : f.enable q <;> simp only [List.filter_cons, h, Bool.false_eq_true, ite_true, ite_false]
  rw [List.foldl_cons]
  exact foldl_kept _ _ _ _

theorem survivors_append (fs gs : List (Filter Q C)) (q : Q) (xs : List C) :
    survivors (fs ++ gs) q xs = survivors gs q (survivors fs q xs) := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih => simp only [List.cons_append, survivors_cons, ih]

-- A disabled filter has no effect wherever it sits.
theorem disabled_skips (fs gs : List (Filter Q C)) (f : Filter Q C) (q : Q) (xs : List C)
    (h : f.enable q = false) : survivors (fs ++ f :: gs) q xs = survivors (fs ++ gs) q xs := by
  simp [survivors_append, survivors_cons, h]

-- Only the enabled filters matter.
theorem only_enabled (fs : List (Filter Q C)) (q : Q) (xs : List C) :
    survivors (fs.filter (·.enable q)) q xs = survivors fs q xs := by
  simp [survivors, runFilters, List.filter_filter]

theorem gates_commute (n m : String) (e d : Q → Bool) (k l : Q → C → Bool)
    (q : Q) (xs : List C) :
    survivors [gate n e k, gate m d l] q xs = survivors [gate m d l, gate n e k] q xs := by
  simp only [survivors_cons, survivors_nil, gate, partition]
  by_cases a : e q = true <;> by_cases b : d q = true <;>
    simp [a, b, List.filter_filter, Bool.and_comm]

-- `view` hides whatever a filter may edit.
def Conserves (view : C → D) (f : Filter Q C) : Prop :=
  ∀ q xs, (((f.run q xs).1 ++ (f.run q xs).2).map view).Perm (xs.map view)

def InOrder (view : C → D) (f : Filter Q C) : Prop :=
  ∀ q xs, ((f.run q xs).1.map view).Sublist (xs.map view)

theorem conserves_foldl (view : C → D) (fs : List (Filter Q C)) (h : ∀ f ∈ fs, Conserves view f)
    (q : Q) (k r : List C) :
    let s := fs.foldl (fun s f => let t := f.run q s.1; (t.1, s.2 ++ t.2)) (k, r)
    ((s.1 ++ s.2).map view).Perm ((k ++ r).map view) := by
  induction fs generalizing k r with
  | nil => exact .refl _
  | cons f fs ih =>
    simp only [List.foldl_cons]
    refine (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _ _).trans ?_
    have hf := h f List.mem_cons_self q k
    simp only [List.map_append] at hf ⊢
    calc _ = List.map view (f.run q k).1 ++ (List.map view r ++ List.map view (f.run q k).2) := by simp
      _ |>.Perm (List.map view (f.run q k).1 ++ (List.map view (f.run q k).2 ++ List.map view r)) :=
        List.Perm.append_left _ List.perm_append_comm
      _ = (List.map view (f.run q k).1 ++ List.map view (f.run q k).2) ++ List.map view r := by simp
      _ |>.Perm _ := hf.append_right _

-- Survivors plus the removal log are the input, item for item.
theorem runner_conserves (view : C → D) (fs : List (Filter Q C)) (q : Q) (xs : List C)
    (h : ∀ f ∈ fs, Conserves view f) :
    (((runFilters fs q xs).1 ++ (runFilters fs q xs).2).map view).Perm (xs.map view) := by
  have := conserves_foldl view (fs.filter (·.enable q))
    (fun f hf => h f (List.mem_filter.mp hf).1) q xs []
  simpa [runFilters] using this

theorem runner_in_order (view : C → D) (fs : List (Filter Q C)) (q : Q) (xs : List C)
    (h : ∀ f ∈ fs, InOrder view f) :
    ((survivors fs q xs).map view).Sublist (xs.map view) := by
  induction fs generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons f fs ih =>
    rw [survivors_cons]
    refine (ih _ fun g hg => h g (List.mem_cons_of_mem _ hg)).trans ?_
    split
    · exact h f List.mem_cons_self q xs
    · exact List.Sublist.refl _

theorem kept_mem (view : C → D) {f : Filter Q C} (h : Conserves view f) {q xs y}
    (hy : y ∈ (f.run q xs).1) : ∃ x ∈ xs, view x = view y := by
  have := (h q xs).mem_iff (a := view y) |>.mp
    (List.mem_map_of_mem (List.mem_append_left _ hy))
  simpa using this

theorem survivor_mem (view : C → D) {fs : List (Filter Q C)} (h : ∀ f ∈ fs, Conserves view f)
    {q xs y} (hy : y ∈ survivors fs q xs) : ∃ x ∈ xs, view x = view y := by
  have := (runner_conserves view fs q xs h).mem_iff (a := view y) |>.mp
    (List.mem_map_of_mem (List.mem_append_left _ hy))
  simpa using this

-- Unique keys stay unique through any conserving stages.
theorem survivors_nodup (view : C → D) {fs : List (Filter Q C)} (h : ∀ f ∈ fs, Conserves view f)
    (q : Q) (xs : List C) (hn : (xs.map view).Nodup) : ((survivors fs q xs).map view).Nodup := by
  have := (runner_conserves view fs q xs h).nodup_iff.mpr hn
  rw [List.map_append] at this
  exact (List.nodup_append.mp this).1

-- The central composition rule. If stage f is on and guarantees P, P holds at
-- the end of any conserving continuation, provided `view` determines P.
theorem stage_guarantee (view : C → D) {pre post : List (Filter Q C)} {f : Filter Q C}
    {q : Q} {xs : List C} (P : C → Prop) (hv : ∀ a b, view a = view b → P a → P b)
    (hpost : ∀ g ∈ post, Conserves view g) (on : f.enable q = true)
    (hf : ∀ ys, ∀ y ∈ (f.run q ys).1, P y) :
    ∀ y ∈ survivors (pre ++ f :: post) q xs, P y := by
  intro y hy
  rw [survivors_append, survivors_cons, on] at hy
  obtain ⟨x, hx, e⟩ := survivor_mem view hpost hy
  exact hv _ _ e (hf _ _ hx)

theorem partition_perm (p : C → Bool) (xs : List C) :
    ((partition p xs).1 ++ (partition p xs).2).Perm xs := by
  simpa [partition] using List.filter_append_perm p xs

theorem gate_conserves (view : C → D) (n : String) (e : Q → Bool) (k : Q → C → Bool) :
    Conserves view (gate n e k) := fun q xs => (partition_perm (k q) xs).map view

theorem gate_in_order (view : C → D) (n : String) (e : Q → Bool) (k : Q → C → Bool) :
    InOrder view (gate n e k) := fun _ _ => (List.filter_sublist).map view

theorem gate_keeps (n : String) (e : Q → Bool) (k : Q → C → Bool) (q : Q) (ys : List C) :
    ∀ y ∈ ((gate n e k).run q ys).1, k q y = true := fun _ hy => (List.mem_filter.mp hy).2

/-! ## Duplicates -/

-- Everything about a candidate except its retrieval sources.
def strip (c : Cand) : Cand := {c with sources := []}

@[simp] theorem strip_sources (c : Cand) (s : List Served) : strip {c with sources := s} = strip c := rfl

def SourceFree (key : Cand → α) : Prop := ∀ c, key (strip c) = key c

theorem SourceFree.eq {key : Cand → α} (h : SourceFree key) {a b : Cand}
    (e : strip a = strip b) : key a = key b := by rw [← h a, ← h b, e]

theorem id_free : SourceFree Cand.id := fun _ => rfl
theorem original_free : SourceFree Cand.original := fun _ => rfl

theorem absorb_strip (key : Cand → UInt64) (x : Cand) (ks : List Cand) :
    (absorb key x ks).map strip = ks.map strip := by
  induction ks with
  | nil => rfl
  | cons k ks ih => unfold absorb; split <;> simp [ih]

theorem dedup_loop_conserves (key : Cand → UInt64) (xs kept gone : List Cand) :
    (((dedupLoop key kept gone xs).1 ++ (dedupLoop key kept gone xs).2).map strip).Perm
      ((kept ++ gone ++ xs).map strip) := by
  induction xs generalizing kept gone with
  | nil => simp [dedupLoop]
  | cons x xs ih =>
    unfold dedupLoop
    split
    · refine (ih _ _).trans (.of_eq ?_)
      simp [absorb_strip]
    · refine (ih _ _).trans ?_
      simp only [List.map_append, List.append_assoc, List.map_cons, List.map_nil]
      refine List.Perm.append_left _ ?_
      simpa using (List.perm_middle (l₁ := gone.map strip) (a := strip x) (l₂ := xs.map strip)).symm

-- First candidate for each key, sources ignored.
def firsts (key : Cand → UInt64) (seen : List UInt64) : List Cand → List Cand
  | [] => []
  | x :: xs => if seen.contains (key x) then firsts key seen xs
      else x :: firsts key (seen ++ [key x]) xs

theorem firsts_cons (key : Cand → UInt64) (seen : List UInt64) (x : Cand) (xs : List Cand) :
    firsts key seen (x :: xs) = if seen.contains (key x) then firsts key seen xs
      else x :: firsts key (seen ++ [key x]) xs := rfl

theorem dedup_loop_firsts {key : Cand → UInt64} (hk : SourceFree key) (xs kept gone : List Cand) :
    (dedupLoop key kept gone xs).1.map strip =
      kept.map strip ++ (firsts key (kept.map key) xs).map strip := by
  induction xs generalizing kept gone with
  | nil => simp [dedupLoop, firsts]
  | cons x xs ih =>
    have he : kept.any (sameKey key x) = (kept.map key).contains (key x) := by
      simp only [List.contains_eq_any_beq, List.any_map]
      congr 1; funext k; simp only [sameKey, Function.comp, Bool.beq_comm]
    have hm : (absorb key x kept).map key = kept.map key := by
      have := congrArg (List.map key) (absorb_strip key x kept)
      simpa [List.map_map, Function.comp_def, hk _] using this
    unfold dedupLoop firsts
    rw [he]
    split
    · rw [ih, hm, absorb_strip]
    · rw [ih]; simp

-- The filter keeps exactly the first candidate for every key, in order.
theorem dedup_keeps_firsts {key : Cand → UInt64} (hk : SourceFree key) (xs : List Cand) :
    (deduplicate key xs).1.map strip = (firsts key [] xs).map strip := by
  simpa [deduplicate] using dedup_loop_firsts hk xs [] []

theorem firsts_sublist (key : Cand → UInt64) (seen : List UInt64) (xs : List Cand) :
    (firsts key seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold firsts
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

theorem firsts_spec (key : Cand → UInt64) (seen : List UInt64) (xs : List Cand) :
    ((firsts key seen xs).map key).Nodup ∧ ∀ x ∈ firsts key seen xs, key x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [firsts]
  | cons x xs ih =>
    unfold firsts
    split
    · exact ih _
    · next h =>
      have h' : key x ∉ seen := by simpa using h
      have hi := ih (seen ++ [key x])
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hi.1⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
        exact hi.2 y hy (by simp [e])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h'
        · exact fun hs => hi.2 y hy (by simp [hs])

theorem dedup_conserves (key : Cand → UInt64) (xs : List Cand) :
    (((deduplicate key xs).1 ++ (deduplicate key xs).2).map strip).Perm (xs.map strip) := by
  simpa [deduplicate] using dedup_loop_conserves key xs [] []

theorem dedup_in_order {key : Cand → UInt64} (hk : SourceFree key) (xs : List Cand) :
    ((deduplicate key xs).1.map strip).Sublist (xs.map strip) := by
  rw [dedup_keeps_firsts hk]; exact (firsts_sublist key [] xs).map _

theorem map_key_strip {key : Cand → α} (hk : SourceFree key) (xs : List Cand) :
    (xs.map strip).map key = xs.map key := by
  simp [List.map_map, Function.comp_def, hk _]

theorem dedup_unique {key : Cand → UInt64} (hk : SourceFree key) (xs : List Cand) :
    ((deduplicate key xs).1.map key).Nodup := by
  rw [← map_key_strip hk, dedup_keeps_firsts hk, map_key_strip hk]
  exact (firsts_spec key [] xs).1

-- No key disappears during duplicate removal itself.
theorem firsts_cover (key : Cand → UInt64) (seen : List UInt64) (xs : List Cand) :
    ∀ x ∈ xs, key x ∉ seen → ∃ y ∈ firsts key seen xs, key y = key x := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    intro x hx hs
    unfold firsts
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ite_eq_right (by simpa using hs)]
      exact ⟨x, List.mem_cons_self, rfl⟩
    · split
      · exact ih _ x hx hs
      · by_cases e : key x = key a
        · exact ⟨a, List.mem_cons_self, e.symm⟩
        · obtain ⟨y, hy, h⟩ := ih (seen ++ [key a]) x hx (by simp [hs, e])
          exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

-- Sources from every duplicate reach the survivor, in input order.
theorem absorb_sources {key : Cand → UInt64} (x : Cand) (kept : List Cand)
    (hn : (kept.map key).Nodup) :
    ∀ k ∈ absorb key x kept, ∃ o ∈ kept, strip o = strip k ∧
      k.sources = o.sources ++ if key o = key x then x.sources else [] := by
  induction kept with
  | nil => simp [absorb]
  | cons a ks ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    intro k hk'
    unfold absorb at hk'
    split at hk'
    · next e =>
      have e : key a = key x := by simpa [sameKey] using e
      rcases List.mem_cons.mp hk' with rfl | hm
      · exact ⟨a, List.mem_cons_self, rfl, by simp [e]⟩
      · refine ⟨k, List.mem_cons_of_mem _ hm, rfl, ?_⟩
        have : key k ≠ key x := fun h => hn.1 (by rw [e, ← h]; exact List.mem_map_of_mem hm)
        simp [this]
    · next e =>
      have e : key a ≠ key x := by simpa [sameKey] using e
      rcases List.mem_cons.mp hk' with rfl | hm
      · exact ⟨k, List.mem_cons_self, rfl, by simp [e]⟩
      · obtain ⟨o, ho, h⟩ := ih hn.2 k hm
        exact ⟨o, List.mem_cons_of_mem _ ho, h⟩

def sourcesOf (key : Cand → UInt64) (k : UInt64) (xs : List Cand) : List Served :=
  (xs.filter (key · == k)).flatMap (·.sources)

theorem dedup_loop_sources {key : Cand → UInt64} (hk : SourceFree key)
    (xs kept gone done : List Cand) (hn : (kept.map key).Nodup)
    (hs : ∀ k ∈ kept, k.sources = sourcesOf key (key k) done)
    (hd : ∀ d ∈ done, key d ∈ kept.map key) :
    ∀ k ∈ (dedupLoop key kept gone xs).1, k.sources = sourcesOf key (key k) (done ++ xs) := by
  induction xs generalizing kept gone done with
  | nil => simpa [dedupLoop] using hs
  | cons x xs ih =>
    unfold dedupLoop
    have hm : (absorb key x kept).map key = kept.map key := by
      rw [← map_key_strip hk, absorb_strip, map_key_strip hk]
    rw [show done ++ x :: xs = (done ++ [x]) ++ xs by simp]
    split
    · next h =>
      have h : key x ∈ kept.map key := by
        obtain ⟨k, a, b⟩ := List.any_eq_true.mp h
        exact List.mem_map.mpr ⟨k, a, by simpa [sameKey] using b⟩
      refine ih _ _ _ (by rwa [hm]) ?_ ?_
      · intro k hk'
        obtain ⟨o, ho, e, s⟩ := absorb_sources x kept hn k hk'
        have ek := hk.eq e
        rw [s, hs o ho, ek]
        simp only [sourcesOf, List.filter_append, List.flatMap_append, ← ek]
        by_cases c : key x = key o
        · simp [c]
        · simp [c, Ne.symm c]
      · intro d hd'
        rw [hm]
        rcases List.mem_append.mp hd' with h1 | h1
        · exact hd d h1
        · simp at h1; exact h1 ▸ h
    · next h =>
      have h : key x ∉ kept.map key := by
        intro hc
        obtain ⟨k, a, b⟩ := List.mem_map.mp hc
        exact h (List.any_eq_true.mpr ⟨k, a, by simp [sameKey, b]⟩)
      refine ih _ _ _ ?_ ?_ ?_
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
        intro a ha b hb e
        simp at hb; exact h (hb ▸ e ▸ ha)
      · intro k hk'
        rcases List.mem_append.mp hk' with h1 | h1
        · have : key x ≠ key k := fun e => h (e ▸ List.mem_map_of_mem h1)
          rw [hs k h1]; simp [sourcesOf, List.filter_append, this]
        · simp at h1; subst h1
          have : done.filter (key · == key k) = [] := by
            rw [List.filter_eq_nil_iff]
            intro d hd' e
            have := hd d hd'
            rw [beq_iff_eq.mp e] at this
            exact h this
          simp [sourcesOf, List.filter_append, this]
      · intro d hd'
        rcases List.mem_append.mp hd' with h1 | h1
        · simpa using Or.inl (by simpa using hd d h1)
        · simp at h1; simp [h1]

theorem dedup_merges_sources {key : Cand → UInt64} (hk : SourceFree key) (xs : List Cand) :
    ∀ k ∈ (deduplicate key xs).1, k.sources = sourcesOf key (key k) xs := by
  simpa [deduplicate] using dedup_loop_sources hk xs [] [] [] (by simp) (by simp) (by simp)

-- Exact effect of order, for a gate that ignores sources.
-- Removing duplicates first: a key survives only if its first candidate passes.
theorem dedup_then_gate {key : Cand → UInt64} (hk : SourceFree key) (p : Cand → Bool)
    (hp : SourceFree p) (xs : List Cand) :
    ((deduplicate key xs).1.filter p).map strip = ((firsts key [] xs).filter p).map strip := by
  have aux (ys : List Cand) : (ys.filter p).map strip = (ys.map strip).filter p := by
    rw [List.filter_map]; congr 1; exact List.filter_congr fun a _ => (hp a).symm
  rw [aux, aux, dedup_keeps_firsts hk]

-- Gating first: a key survives if any candidate passes.
theorem gate_then_dedup {key : Cand → UInt64} (hk : SourceFree key) (p : Cand → Bool)
    (xs : List Cand) (k : UInt64) :
    k ∈ (deduplicate key (xs.filter p)).1.map key ↔ ∃ x ∈ xs, p x = true ∧ key x = k := by
  rw [← map_key_strip hk, dedup_keeps_firsts hk, map_key_strip hk]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    have := List.mem_filter.mp ((firsts_sublist key [] _).mem hy)
    exact ⟨y, this.1, this.2, e⟩
  · rintro ⟨x, hx, hp, rfl⟩
    obtain ⟨y, hy, e⟩ := firsts_cover key [] _ x (List.mem_filter.mpr ⟨hx, hp⟩) (by simp)
    exact List.mem_map.mpr ⟨y, hy, e⟩

-- The two orders agree when the gate gives one answer per key.
theorem firsts_filter (key : Cand → UInt64) (p : Cand → Bool)
    (hp : ∀ a b, key a = key b → p a = p b) (seen seen' : List UInt64) (xs : List Cand)
    (h : ∀ x ∈ xs, p x = true → (key x ∈ seen ↔ key x ∈ seen')) :
    firsts key seen' (xs.filter p) = (firsts key seen xs).filter p := by
  induction xs generalizing seen seen' with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht : ∀ y ∈ xs, p y = true → (key y ∈ seen ↔ key y ∈ seen') :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases px : p x with
    | true =>
      rw [List.filter_cons_of_pos px, firsts_cons, firsts_cons]
      by_cases c : key x ∈ seen
      · rw [ite_eq_left (by simpa using (hx px).mp c), ite_eq_left (by simpa using c)]
        exact ih _ _ ht
      · rw [ite_eq_right (by simpa using fun z => c ((hx px).mpr z)), ite_eq_right (by simpa using c),
          List.filter_cons_of_pos px]
        congr 1
        exact ih _ _ fun y hy py => by simp [ht y hy py]
    | false =>
      rw [List.filter_cons_of_neg (by simp [px]), firsts_cons]
      split
      · exact ih _ _ ht
      · rw [List.filter_cons_of_neg (by simp [px])]
        refine ih _ _ fun y hy py => ?_
        have : key y ≠ key x := fun e => by simp [hp y x e, px] at py
        simp [ht y hy py, this]

theorem orders_agree {key : Cand → UInt64} (hk : SourceFree key) (p : Cand → Bool)
    (hp : SourceFree p) (same : ∀ a b, key a = key b → p a = p b) (xs : List Cand) :
    ((deduplicate key xs).1.filter p).map strip = (deduplicate key (xs.filter p)).1.map strip := by
  rw [dedup_then_gate hk p hp, dedup_keeps_firsts hk,
    firsts_filter key p same [] [] xs (by simp)]

/-! ## Fair-share allocation, for every candidate list and budget -/

def slots (g : List (Option Served × Nat)) (k : Option Served) : Nat := (g.lookup k).getD 0

theorem slots_nil (k : Option Served) : slots [] k = 0 := rfl

theorem slots_cons (e : Option Served × Nat) (g : List (Option Served × Nat)) (k : Option Served) :
    slots (e :: g) k = if e.1 = k then e.2 else slots g k := by
  obtain ⟨a, n⟩ := e
  unfold slots
  by_cases h : a = k
  · subst h; simp
  · have : (k == a) = false := by simpa using Ne.symm h
    simp [List.lookup, this, h]

def groupSize (k : Option Served) (xs : List Cand) : Nat := (xs.filter (servedType · == k)).length

theorem groupSize_cons (k : Option Served) (x : Cand) (xs : List Cand) :
    groupSize k (x :: xs) = groupSize k xs + if servedType x = k then 1 else 0 := by
  unfold groupSize
  by_cases h : servedType x = k <;> simp [h]

theorem bump_spec (k : Option Served) (g : List (Option Served × Nat)) :
    (∀ j, slots (bump k g) j = slots g j + if k = j then 1 else 0) ∧
    ((bump k g).map (·.2)).sum = (g.map (·.2)).sum + 1 ∧
    (∀ j, j ∈ (bump k g).map (·.1) ↔ j = k ∨ j ∈ g.map (·.1)) ∧
    ((g.map (·.1)).Nodup → ((bump k g).map (·.1)).Nodup) := by
  induction g with
  | nil => simp [bump, slots_cons, slots_nil]
  | cons e g ih =>
    obtain ⟨a, b, c, d⟩ := ih
    unfold bump
    split
    · next h =>
      subst h
      refine ⟨fun j => ?_, ?_, ?_, ?_⟩
      · simp only [slots_cons]; split <;> simp_all
      · simp; omega
      · simp
      · simp
    · next h =>
      refine ⟨fun j => ?_, ?_, ?_, ?_⟩
      · simp only [slots_cons, a j]; split
        · next hj => simp [← hj, Ne.symm h]
        · rfl
      · simp only [List.map_cons, List.sum_cons, b]; omega
      · intro j; simp only [List.map_cons, List.mem_cons, c j]
        constructor <;> (rintro (h | h | h) <;> simp [h])
      · intro hn
        simp only [List.map_cons, List.nodup_cons] at hn ⊢
        exact ⟨fun hm => (c _).mp hm |>.elim h hn.1, d hn.2⟩

theorem tally_from (xs : List Cand) (g : List (Option Served × Nat)) :
    let t := xs.foldl (fun g c => bump (servedType c) g) g
    (∀ j, slots t j = slots g j + groupSize j xs) ∧
    (t.map (·.2)).sum = (g.map (·.2)).sum + xs.length ∧
    ((g.map (·.1)).Nodup → (t.map (·.1)).Nodup) := by
  induction xs generalizing g with
  | nil => simp [groupSize]
  | cons x xs ih =>
    obtain ⟨a, b, c⟩ := ih (bump (servedType x) g)
    obtain ⟨p, q, _, s⟩ := bump_spec (servedType x) g
    refine ⟨fun j => ?_, ?_, fun h => c (s h)⟩
    · simp only [List.foldl_cons, a j, p j, groupSize_cons]; omega
    · simp only [List.foldl_cons, b, q, List.length_cons]; omega

theorem tally_spec (xs : List Cand) :
    (∀ j, slots (tally xs) j = groupSize j xs) ∧
    ((tally xs).map (·.2)).sum = xs.length ∧ ((tally xs).map (·.1)).Nodup := by
  have := tally_from xs []
  simpa [tally, slots_nil] using this

theorem insertRem_perm (a : Nat × Nat) (xs : List (Nat × Nat)) :
    (insertRem a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b bs ih =>
    unfold insertRem
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b bs)

theorem sortRem_perm (xs : List (Nat × Nat)) : (xs.foldr insertRem []).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact (insertRem_perm a _).trans (ih.cons a)

theorem map_zipIdx (ds : List Nat) (f : Nat → α) : ds.map f = ds.zipIdx.map fun e => f e.1 := by
  conv => lhs; rw [← List.zipIdx_map_fst 0 ds, List.map_map]
  rfl

theorem getD_of_zipIdx {ds : List Nat} {d i : Nat} (h : (d, i) ∈ ds.zipIdx) : ds.getD i 0 = d := by
  have := List.mem_zipIdx_iff_getElem?.mp h
  simp at this
  simp [List.getD, this]

theorem count_indices (p : Nat → Bool) (ds : List Nat) :
    ((ds.zipIdx.map (·.2)).filter fun i => p (ds.getD i 0)).length = (ds.filter p).length := by
  rw [List.filter_map, List.length_map]
  have : ds.zipIdx.filter ((fun i => p (ds.getD i 0)) ∘ (·.2)) = ds.zipIdx.filter (p ∘ (·.1)) :=
    List.filter_congr fun ⟨d, i⟩ h => by simp only [Function.comp, getD_of_zipIdx h]
  rw [this]
  conv => rhs; rw [← List.zipIdx_map_fst 0 ds, List.filter_map, List.length_map]

theorem remainder_sum (ds : List Nat) (b n : Nat) :
    n * (ds.map (· * b / n)).sum + (ds.map (· * b % n)).sum = ds.sum * b := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    have := Nat.div_add_mod (d * b) n
    omega

theorem remainder_bound (ds : List Nat) (b n : Nat) (hb : b < n) :
    (ds.map (· * b % n)).sum ≤ n * (ds.filter fun d => d * b / n < d).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : d * b / n < d
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, Nat.mul_succ]
      have := Nat.mod_lt (d * b) (show n > 0 by omega)
      omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      have : d = 0 := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · exact h0
        · refine absurd ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_) h
          exact (Nat.mul_lt_mul_left h0).mpr hb
      subst this; simpa using ih

theorem floors_fit (ds : List Nat) (b : Nat) (hb : b < ds.sum) :
    (ds.map (· * b / ds.sum)).sum ≤ b := by
  have := remainder_sum ds b ds.sum
  exact Nat.le_of_mul_le_mul_left (by omega) (show 0 < ds.sum by omega)

theorem extras_spec (ds : List Nat) (b : Nat) (hb : b < ds.sum) :
    (extras ds b).length = b - (ds.map (· * b / ds.sum)).sum ∧ (extras ds b).Nodup ∧
    ∀ i ∈ extras ds b, i ∈ ds.zipIdx.map (·.2) ∧ ds.getD i 0 * b / ds.sum < ds.getD i 0 := by
  unfold extras
  have hp : (((ds.zipIdx.map fun (d, i) => (d * b % ds.sum, i)).foldr insertRem []).map (·.2)).Perm
      (ds.zipIdx.map (·.2)) := by
    refine ((sortRem_perm _).map (·.2)).trans (.of_eq ?_)
    rw [List.map_map]; rfl
  have hl := (hp.filter fun i => decide (ds.getD i 0 * b / ds.sum < ds.getD i 0)).length_eq
  rw [count_indices (fun d => decide (d * b / ds.sum < d))] at hl
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_take, hl]
    refine Nat.min_eq_left (Nat.le_of_mul_le_mul_left ?_ (show 0 < ds.sum by omega))
    have a := remainder_sum ds b ds.sum
    have c := remainder_bound ds b ds.sum hb
    rw [Nat.mul_sub]; omega
  · refine (List.take_sublist _ _).nodup (List.filter_sublist.nodup (hp.nodup_iff.mpr ?_))
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · intro i hi
    have := List.mem_filter.mp (List.mem_of_mem_take hi)
    exact ⟨hp.mem_iff.mp this.1, by simpa using this.2⟩

theorem share_le (ds : List Nat) (b : Nat) (hb : b < ds.sum) :
    ∀ e ∈ ds.zipIdx, e.1 * b / ds.sum + (if (extras ds b).contains e.2 then 1 else 0) ≤ e.1 := by
  rintro ⟨d, i⟩ h
  split
  · next hc =>
    have := ((extras_spec ds b hb).2.2 i (by simpa using hc)).2
    rw [getD_of_zipIdx h] at this
    exact this
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right d (Nat.le_of_lt hb))

theorem indicator_sum (ws : List Nat) (hw : ws.Nodup) (is : List Nat) (hi : is.Nodup)
    (h : ∀ w ∈ ws, w ∈ is) : (is.map fun i => if ws.contains i then 1 else 0).sum = ws.length := by
  have : (is.filter ws.contains).Perm ws := by
    refine (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hi) hw).mpr fun a => ?_
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨(·.2), fun x => ⟨h a x, x⟩⟩
  rw [← this.length_eq]
  clear this h hi hw
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases c : ws.contains i = true
    · rw [List.filter_cons_of_pos c]; simp only [List.map_cons, List.sum_cons, c, ih]; simp; omega
    · rw [List.filter_cons_of_neg c]; simp only [List.map_cons, List.sum_cons, c, ih]; simp

theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

-- The whole budget is assigned, never more, whatever the group sizes.
theorem shares_sum (ds : List Nat) (b : Nat) : (shares ds b).sum = min b ds.sum := by
  unfold shares
  simp only
  split
  · next h => rcases h with h | h <;> omega
  · next h =>
    have hb : b < ds.sum := by omega
    obtain ⟨a, c, d⟩ := extras_spec ds b hb
    rw [sum_map_add ds.zipIdx (fun e => e.1 * b / ds.sum)
      (fun e => if (extras ds b).contains e.2 then 1 else 0)]
    have e1 : (ds.zipIdx.map fun e => e.1 * b / ds.sum).sum = (ds.map (· * b / ds.sum)).sum := by
      rw [map_zipIdx ds]
    have e2 := indicator_sum (extras ds b) c (ds.zipIdx.map (·.2))
      (by rw [List.zipIdx_map_snd]; exact List.nodup_range') (fun w hw => (d w hw).1)
    rw [List.map_map] at e2
    simp only [Function.comp_def] at e2
    have := floors_fit ds b hb
    rw [e1, e2, a]; omega

-- Each group gets its exact proportion, rounded down or up by less than one slot.
theorem quota_rule (ds : List Nat) (b : Nat) (hb : b < ds.sum) :
    ∀ s ∈ (shares ds b).zip ds, s.2 * b / ds.sum ≤ s.1 ∧ s.1 ≤ s.2 * b / ds.sum + 1 ∧ s.1 ≤ s.2 := by
  intro s hs
  have : shares ds b = ds.zipIdx.map fun e =>
      e.1 * b / ds.sum + if (extras ds b).contains e.2 then 1 else 0 := by
    unfold shares; rw [ite_eq_right (by omega)]
  rw [this] at hs
  have hs : s ∈ (ds.zipIdx.map fun e =>
      e.1 * b / ds.sum + if (extras ds b).contains e.2 then 1 else 0).zip (ds.zipIdx.map (·.1)) := by
    rwa [List.zipIdx_map_fst]
  rw [List.zip_map', List.mem_map] at hs
  obtain ⟨e, he, rfl⟩ := hs
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (by split <;> omega) _, share_le ds b hb e he⟩

theorem spend_spec (k : Option Served) (g : List (Option Served × Nat)) :
    match spend k g with
    | none => slots g k = 0
    | some g' => slots g k > 0 ∧ (∀ j, slots g' j = slots g j - if k = j then 1 else 0) ∧
        (g'.map (·.2)).sum + 1 = (g.map (·.2)).sum ∧ g'.map (·.1) = g.map (·.1) := by
  induction g with
  | nil => simp [spend, slots_nil]
  | cons e g ih =>
    unfold spend
    by_cases h : e.1 = k
    · subst h
      by_cases z : e.2 = 0
      · simp [slots_cons, z]
      · simp only [z, ite_true, ite_false]
        refine ⟨by simp [slots_cons]; omega, fun j => ?_, by simp; omega, by simp⟩
        simp only [slots_cons]; split <;> simp
    · simp only [h, ite_false]
      cases hs : spend k g with
      | none => rw [hs] at ih; simpa [slots_cons, h] using ih
      | some g' =>
        rw [hs] at ih
        obtain ⟨a, b, c, d⟩ := ih
        refine ⟨by simpa [slots_cons, h] using a, fun j => ?_, ?_, by simp [d]⟩
        · simp only [slots_cons, b j]; split
          · next hj => simp [← hj, Ne.symm h]
          · rfl
        · simp only [List.map_cons, List.sum_cons]; omega

-- Inside a group the mask keeps the earliest members, up to that group's share.
theorem walk_group (k : Option Served) (xs : List Cand) (g : List (Option Served × Nat)) :
    (walk g xs).1.filter (servedType · == k) = (xs.filter (servedType · == k)).take (slots g k) := by
  induction xs generalizing g with
  | nil => simp [walk]
  | cons x xs ih =>
    have sp := spend_spec (servedType x) g
    unfold walk
    cases hs : spend (servedType x) g with
    | none =>
      rw [hs] at sp
      simp only [ih]
      by_cases h : servedType x = k
      · subst h; simp only at sp; simp [sp]
      · simp [h]
    | some g' =>
      rw [hs] at sp
      obtain ⟨a, b, _, _⟩ := sp
      by_cases h : servedType x = k
      · subst h
        obtain ⟨n, hn⟩ : ∃ n, slots g (servedType x) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos a).symm⟩
        simp [ih, b, hn]
      · simp [ih, b, h]

theorem empty_slots (g : List (Option Served × Nat)) (hn : (g.map (·.1)).Nodup)
    (h : ∀ k, slots g k = 0) : (g.map (·.2)).sum = 0 := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    have h1 := h e.1
    rw [slots_cons] at h1
    simp only [ite_true] at h1
    have : ∀ k, slots g k = 0 := fun k => by
      by_cases c : e.1 = k
      · subst c
        have : g.lookup e.1 = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          simpa using fun c : e.1 = p.1 => hn.1 (by rw [c]; exact List.mem_map_of_mem hp)
        simp [slots, this]
      · have := h k; rw [slots_cons] at this; simpa [c] using this
    simp [ih hn.2 this, h1]

theorem walk_length (xs : List Cand) (g : List (Option Served × Nat))
    (hn : (g.map (·.1)).Nodup) (h : ∀ k, slots g k ≤ groupSize k xs) :
    (walk g xs).1.length = (g.map (·.2)).sum := by
  induction xs generalizing g with
  | nil => simp [walk, empty_slots g hn (by simpa [groupSize] using h)]
  | cons x xs ih =>
    have sp := spend_spec (servedType x) g
    unfold walk
    cases hs : spend (servedType x) g with
    | none =>
      rw [hs] at sp
      simp only at sp
      refine ih g hn fun k => ?_
      have := h k
      rw [groupSize_cons] at this
      split at this
      · next e => subst e; omega
      · omega
    | some g' =>
      rw [hs] at sp
      obtain ⟨a, b, c, d⟩ := sp
      have := ih g' (by rwa [d]) fun k => by
        have := h k
        rw [groupSize_cons] at this
        rw [b k]; split at this <;> simp_all <;> omega
      simp only [List.length_cons, this]; omega

theorem slots_zip (g : List (Option Served × Nat)) (n : Nat) (f : Nat × Nat → Nat)
    (h : ∀ e ∈ (g.map (·.2)).zipIdx n, f e ≤ e.1) (k : Option Served) :
    slots ((g.map (·.1)).zip (((g.map (·.2)).zipIdx n).map f)) k ≤ slots g k := by
  induction g generalizing n with
  | nil => simp [slots_nil]
  | cons e g ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.zip_cons_cons, slots_cons]
    split
    · exact h (e.2, n) (by simp)
    · exact ih (n + 1) fun e he => h e (by simp [he])

theorem quotas_spec (b : Nat) (xs : List Cand) :
    ((quotas b xs).map (·.1)).Nodup ∧ ((quotas b xs).map (·.2)).sum = min b xs.length ∧
    ∀ k, slots (quotas b xs) k ≤ groupSize k xs := by
  obtain ⟨a, s, n⟩ := tally_spec xs
  have hl : (shares ((tally xs).map (·.2)) b).length = (tally xs).length := by
    unfold shares; simp only; split <;> simp
  unfold quotas
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [List.map_fst_zip (by simp [hl])]; exact n
  · rw [List.map_snd_zip (by simp [hl]), shares_sum, s]
  · rw [← a k]
    unfold shares
    simp only
    split
    · have : ((tally xs).map (·.1)).zip ((tally xs).map (·.2)) = tally xs := by
        rw [List.zip_map']; simp
      rw [this]; exact Nat.le_refl _
    · next h => exact slots_zip _ 0 _ (share_le _ b (by omega)) k

-- Budget in, pool size out. Holds for all inputs, including uneven groups.
theorem fair_share_size (b : Nat) (xs : List Cand) :
    (fairShare b xs).1.length = min b xs.length := by
  obtain ⟨a, s, h⟩ := quotas_spec b xs
  rw [fairShare, walk_length xs _ a h, s]

theorem walk_perm (g : List (Option Served × Nat)) (xs : List Cand) :
    ((walk g xs).1 ++ (walk g xs).2).Perm xs := by
  induction xs generalizing g with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold walk
    split
    · exact (ih _).cons x
    · exact List.perm_middle.trans ((ih _).cons x)

theorem walk_sublist (g : List (Option Served × Nat)) (xs : List Cand) :
    (walk g xs).1.Sublist xs := by
  induction xs generalizing g with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold walk
    split
    · exact (ih _).cons_cons x
    · exact (ih _).cons x

theorem fair_share_fits (b : Nat) (xs : List Cand) (h : xs.length ≤ b) :
    (fairShare b xs).1 = xs :=
  (walk_sublist _ xs).eq_of_length_le (by
    have := fair_share_size b xs; unfold fairShare at this; omega)

-- Adding one slot can still take a slot away from a group.
theorem extra_slot_can_hurt :
    shares [1200, 1200, 430] 2800 = [1187, 1187, 426] ∧
    shares [1200, 1200, 430] 2801 = [1188, 1188, 425] := by decide +kernel

/-! ## Conversations -/

theorem F64.lt_trans {a b c : F64} (h : a.lt b = true) (k : b.lt c = true) : a.lt c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [F64.lt] <;> grind

theorem F64.lt_irrefl (a : F64) : a.lt a = false := by
  cases a <;> simp [F64.lt]

theorem challenge_spec (x : Cand) (ks : List Cand) :
    match challenge x ks with
    | none => ∀ k ∈ ks, conversationId k ≠ conversationId x
    | some (ks', l) => ks'.map conversationId = ks.map conversationId ∧
        (ks' ++ [l]).Perm (ks ++ [x]) ∧
        ∀ d, (∀ k ∈ ks, conversationId k = conversationId d → (convoScore k).lt (convoScore d) = false) →
          ∀ k ∈ ks', (conversationId k = conversationId d → (convoScore k).lt (convoScore d) = false) ∧
            (conversationId k = conversationId x → (ks.map conversationId).Nodup →
              (convoScore k).lt (convoScore x) = false) := by
  induction ks with
  | nil => simp [challenge]
  | cons a ks ih =>
    unfold challenge
    by_cases h : conversationId a = conversationId x
    · simp only [h, ite_true]
      by_cases s : (convoScore a).lt (convoScore x) = true
      · simp only [s, ite_true]
        refine ⟨by simp [h], ?_, fun d hd k hk => ⟨fun e => ?_, fun e hn => ?_⟩⟩
        · exact (List.perm_append_comm (l₁ := x :: ks) (l₂ := [a])).trans
            ((List.perm_append_comm (l₁ := ks) (l₂ := [x])).symm.cons a)
        · rcases List.mem_cons.mp hk with rfl | hk
          · cases c : (convoScore k).lt (convoScore d) with
            | false => rfl
            | true => rw [← hd a List.mem_cons_self (h.trans e)]; exact (F64.lt_trans s c).symm
          · exact hd k (List.mem_cons_of_mem _ hk) e
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact F64.lt_irrefl _
          · simp only [List.map_cons, List.nodup_cons] at hn
            exact absurd (List.mem_map.mpr ⟨k, hk, e.trans h.symm⟩) hn.1
      · simp only [s]
        refine ⟨rfl, .refl _, fun d hd k hk => ⟨hd k hk, fun e hn => ?_⟩⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · simpa using s
        · simp only [List.map_cons, List.nodup_cons] at hn
          exact absurd (List.mem_map.mpr ⟨k, hk, e.trans h.symm⟩) hn.1
    · simp only [h, ite_false]
      cases hc : challenge x ks with
      | none =>
        rw [hc] at ih
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact h
        · exact ih k hk
      | some r =>
        rw [hc] at ih
        obtain ⟨p, q, t⟩ := ih
        refine ⟨by simp [p], by simpa using q.cons a, fun d hd k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hd k List.mem_cons_self, fun e => absurd e h⟩
        · have := t d (fun k hk => hd k (List.mem_cons_of_mem _ hk)) k hk
          exact ⟨this.1, fun e hn => this.2 e (by simp only [List.map_cons, List.nodup_cons] at hn; exact hn.2)⟩

theorem convo_loop (xs kept gone done : List Cand) (hn : (kept.map conversationId).Nodup)
    (hp : (kept ++ gone).Perm done)
    (hb : ∀ d ∈ done, (∃ k ∈ kept, conversationId k = conversationId d) ∧
      ∀ k ∈ kept, conversationId k = conversationId d → (convoScore k).lt (convoScore d) = false) :
    let r := convoLoop kept gone xs
    (r.1.map conversationId).Nodup ∧ (r.1 ++ r.2).Perm (done ++ xs) ∧
    ∀ d ∈ done ++ xs, (∃ k ∈ r.1, conversationId k = conversationId d) ∧
      ∀ k ∈ r.1, conversationId k = conversationId d → (convoScore k).lt (convoScore d) = false := by
  induction xs generalizing kept gone done with
  | nil => simpa [convoLoop] using ⟨hn, hp, hb⟩
  | cons x xs ih =>
    have sp := challenge_spec x kept
    unfold convoLoop
    rw [show done ++ x :: xs = (done ++ [x]) ++ xs by simp]
    cases hc : challenge x kept with
    | none =>
      rw [hc] at sp
      simp only at sp
      refine ih _ _ _ ?_ ?_ ?_
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
        intro a ha b hb e
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        simp at hb; exact sp k hk (e.trans hb)
      · have := hp.append_right [x]
        refine .trans ?_ this
        simp only [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨⟨k, hk, e⟩, h2⟩ := hb d hd
          refine ⟨⟨k, List.mem_append_left _ hk, e⟩, fun j hj ej => ?_⟩
          rcases List.mem_append.mp hj with hj | hj
          · exact h2 j hj ej
          · simp at hj; subst hj; exact absurd (e.trans ej.symm) (sp k hk)
        · simp at hd; subst hd
          refine ⟨⟨d, by simp, rfl⟩, fun j hj ej => ?_⟩
          rcases List.mem_append.mp hj with hj | hj
          · exact absurd ej (sp j hj)
          · simp at hj; subst hj; exact F64.lt_irrefl _
    | some r =>
      rw [hc] at sp
      obtain ⟨p, q, t⟩ := sp
      refine ih _ _ _ (by rwa [p]) ?_ ?_
      · calc r.1 ++ (gone ++ [r.2])
          _ |>.Perm (r.1 ++ ([r.2] ++ gone)) := List.Perm.append_left _ List.perm_append_comm
          _ = (r.1 ++ [r.2]) ++ gone := by simp
          _ |>.Perm ((kept ++ [x]) ++ gone) := q.append_right _
          _ = kept ++ ([x] ++ gone) := by simp
          _ |>.Perm (kept ++ (gone ++ [x])) := List.Perm.append_left _ List.perm_append_comm
          _ = (kept ++ gone) ++ [x] := by simp
          _ |>.Perm (done ++ [x]) := hp.append_right _
      · have cover : ∀ d, (∃ k ∈ kept, conversationId k = conversationId d) →
            ∃ k ∈ r.1, conversationId k = conversationId d := by
          rintro d ⟨k, hk, e⟩
          have : conversationId d ∈ r.1.map conversationId := by
            rw [p, ← e]; exact List.mem_map_of_mem hk
          obtain ⟨j, hj, e⟩ := List.mem_map.mp this
          exact ⟨j, hj, e⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact ⟨cover d (hb d hd).1, fun j hj => (t d (hb d hd).2 j hj).1⟩
        · simp at hd; subst hd
          refine ⟨cover d ?_, fun j hj e => ?_⟩
          · cases hk : kept.any (conversationId · == conversationId d) with
            | true => simpa using hk
            | false =>
              exfalso
              have : ∀ ks : List Cand, ks.any (conversationId · == conversationId d) = false →
                  challenge d ks = none := by
                intro ks
                induction ks with
                | nil => simp [challenge]
                | cons a ks ih2 =>
                  intro h
                  simp only [List.any_cons, Bool.or_eq_false_iff] at h
                  have h1 : conversationId a ≠ conversationId d := by simpa using h.1
                  simp [challenge, h1, ih2 h.2]
              rw [this kept hk] at hc; cases hc
          · -- Nothing is below NaN, so this instance needs no bound.
            exact (t {d with score := some .nan} (fun k _ _ => by
              show F64.lt _ .nan = false
              cases convoScore k <;> rfl) j hj).2 e hn

-- One survivor per conversation, and nothing in the input strictly beats it.
theorem conversation_contract (q : Query) (xs : List Cand) :
    ((dedupConversationFilter.run q xs).1.map conversationId).Nodup ∧
    ((dedupConversationFilter.run q xs).1 ++ (dedupConversationFilter.run q xs).2).Perm xs ∧
    ∀ d ∈ xs, (∃ k ∈ (dedupConversationFilter.run q xs).1, conversationId k = conversationId d) ∧
      ∀ k ∈ (dedupConversationFilter.run q xs).1, conversationId k = conversationId d →
        (convoScore k).lt (convoScore d) = false := by
  simpa [dedupConversationFilter] using convo_loop xs [] [] [] (by simp) (.refl _) (by simp)

theorem challenge_sorted (x : Cand) (ks : List Cand)
    (h : ∀ k ∈ ks, (convoScore k).lt (convoScore x) = false) :
    challenge x ks = if (ks.map conversationId).contains (conversationId x) then some (ks, x)
      else none := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    have ha := h a List.mem_cons_self
    unfold challenge
    by_cases c : conversationId a = conversationId x
    · simp [c, ha]
    · rw [ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
      simp only [c, ite_false, List.map_cons, List.contains_cons]
      have : (conversationId x == conversationId a) = false := by simpa using Ne.symm c
      rw [this, Bool.false_or]
      split <;> rfl

-- On a list already in score order the filter is "first per conversation wins".
theorem conversation_sorted (q : Query) (xs : List Cand)
    (h : xs.Pairwise fun a b => (convoScore a).lt (convoScore b) = false) :
    (dedupConversationFilter.run q xs).1 = firsts conversationId [] xs := by
  suffices ∀ kept gone, (∀ k ∈ kept, ∀ x ∈ xs, (convoScore k).lt (convoScore x) = false) →
      (convoLoop kept gone xs).1 = kept ++ firsts conversationId (kept.map conversationId) xs by
    simpa [dedupConversationFilter] using this [] [] (by simp)
  induction xs with
  | nil => simp [convoLoop, firsts]
  | cons x xs ih =>
    intro kept gone hk
    rw [List.pairwise_cons] at h
    unfold convoLoop
    rw [challenge_sorted x kept fun k hk' => hk k hk' x List.mem_cons_self, firsts_cons]
    have rest : ∀ k ∈ kept, ∀ y ∈ xs, (convoScore k).lt (convoScore y) = false :=
      fun k hk' y hy => hk k hk' y (List.mem_cons_of_mem _ hy)
    cases (kept.map conversationId).contains (conversationId x)
    case true => exact ih h.2 kept _ rest
    case false =>
      have := ih h.2 (kept ++ [x]) gone (by
        intro k hk' y hy
        rcases List.mem_append.mp hk' with hk' | hk'
        · exact rest k hk' y hy
        · simp at hk'; subst hk'; exact h.1 y hy)
      simpa using this

-- A NaN holder is never replaced, and a missing score counts as 0.
theorem nan_and_missing_scores :
    (dedupConversationFilter.run {user := 9} [
      {id := 1, author := 1, score := some .nan, ancestors := [7]},
      {id := 2, author := 1, score := some (.fin 5), ancestors := [7]}]).1.map (·.id) = [1] ∧
    (dedupConversationFilter.run {user := 9} [
      {id := 1, author := 1, score := some (.fin (-1)), ancestors := [7]},
      {id := 2, author := 1, ancestors := [7]}]).1.map (·.id) = [2] := by decide +kernel

/-! ## What each gate does, for any candidate and request -/

-- Hydration that never arrived does not remove anything here.
theorem missing_data_passes (q : Query) (a : UInt64) (i : UInt64)
    (hm : q.muted.contains a.toInt64 = false) (hb : q.blocked.contains a.toInt64 = false) :
    let c : Cand := {id := i, author := a}
    socialOk q c ∧ networkKind q c ∧ visible c ∧ engagementOk q c ∧ !oonSoftNsfw c := by
  have hm' : a.toInt64 ∉ q.muted := by simpa using hm
  have hb' : a.toInt64 ∉ q.blocked := by simpa using hb
  exact ⟨by simp [socialOk, hm', hb'], by simp [networkKind], rfl, by simp [engagementOk], rfl⟩

-- VF distinguishes "no answer" from an explicit NotEvaluated answer.
theorem vf_absent_vs_unevaluated (c : Cand) :
    visible {c with visibility := none} = true ∧
    visible {c with visibility := some .notEvaluated} = false := ⟨rfl, rfl⟩

-- Muting is checked on the posting account only. Reposted and quoted authors are not checked.
theorem muted_original_author_passes (q : Query) (c : Cand) (hb : q.blocked = [])
    (ha : q.muted.contains c.author.toInt64 = false) (h1 : c.authorBlocksViewer = none)
    (h2 : c.quotedBlocksViewer = none) : socialOk q c = true := by
  unfold socialOk
  rw [hb, ha, h1, h2]
  cases c.quotedUser <;> cases c.retweetUser <;> rfl

theorem blocked_everywhere (q : Query) (c : Cand) (u : UInt64) (hu : u.toInt64 ∈ q.blocked)
    (h : c.author = u ∨ c.quotedUser = some u ∨ c.retweetUser = some u) : socialOk q c = false := by
  have : q.blocked.contains u.toInt64 = true := by simpa using hu
  rcases h with h | h | h <;> unfold socialOk <;> rw [h] <;> simp only [this, Option.any_some] <;>
    simp

-- Default network rule. Unknown network status is treated like in-network.
theorem network_default (q : Query) (c : Cand) (h : q.p.enablePhoenixOonReplies = false) :
    networkKind q c = true ↔
      (c.inNetwork = some false → c.retweetOf = none ∧ c.replyTo = none) ∧
      (c.replyTo.isSome → c.ancestors ≠ []) := by
  unfold networkKind
  rw [h]
  cases c.replyTo <;> cases c.retweetOf <;> cases c.ancestors <;>
    rcases c.inNetwork with _ | _ | _ <;> simp

-- An out-of-network reply needs the switch, a home retrieval served type and ancestors.
theorem network_reply (q : Query) (c : Cand) (hn : c.inNetwork = some false)
    (hr : c.replyTo.isSome) (h : networkKind q c = true) :
    q.p.enablePhoenixOonReplies = true ∧ isPhoenixHome c = true ∧ c.retweetOf = none ∧
    c.ancestors ≠ [] ∧ (q.p.phoenixOonRepliesRootOnly = true → c.replyTo = c.conversation) := by
  unfold networkKind at h
  rw [hn, hr] at h
  cases h1 : c.retweetOf <;> cases h2 : c.ancestors <;> cases h3 : isPhoenixHome c <;>
    cases h4 : q.p.enablePhoenixOonReplies <;> cases h5 : q.p.phoenixOonRepliesRootOnly <;>
    simp [h1, h2, h3, h4, h5] at h ⊢
  exact h.2

-- With exact per-ID answers the bloom test is membership in the seen history.
theorem unseen_exact (q : Query) (c : Cand) (own cross : List UInt64)
    (ho : q.ownBloom = [own.contains]) (hc : q.crossBloom = [cross.contains])
    (he : q.p.crossAccountSeenInNetworkExemption = "none") :
    unseen q c = true ↔ ∀ i ∈ related c, i ∉ q.seenIds ∧ i ∉ own ∧ i ∉ cross := by
  unfold unseen crossAccountExempt
  rw [ho, hc, he]
  simp [List.any_eq_false, and_assoc]

-- False positives can only remove more.
theorem bloom_monotone (q : Query) (c : Cand) (extra : UInt64 → Bool)
    (h : unseen {q with ownBloom := extra :: q.ownBloom} c = true) : unseen q c = true := by
  unfold unseen crossAccountExempt at *
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, not_or] at *
  intro i hi
  have := h i hi
  exact ⟨⟨this.1.1, fun k => this.1.2 (by simp only [List.any_cons, k, Bool.or_true])⟩, this.2⟩

-- The backup check does nothing for an empty impression list, which is all the
-- published pipeline can supply: it builds the hydrator but never registers it.
theorem backup_filter_inert (q : Query) (h : q.impressed = []) (xs : List Cand) :
    (previouslySeenPostsBackupFilter.run q xs).1 = xs := by
  simp [previouslySeenPostsBackupFilter, gate, partition, notImpressed, h]

theorem served_filter_default (q : Query) (h : q.p.enableServedFilterAllRequests = true) :
    previouslyServedPostsFilter.enable q = true := by
  simp [previouslyServedPostsFilter, gate, h]

-- A sound prefilter never changes the answer.
theorem prefilter_sound (q : Query) (t : String)
    (h : ∀ t, q.x.mutes q.mutedKeywords t = true → q.x.mayMatch q.mutedKeywords t = true) :
    mutedText q t = q.x.mutes q.mutedKeywords t := by
  unfold mutedText
  split
  · next c =>
    cases m : q.x.mutes q.mutedKeywords t with
    | false => rfl
    | true => simp [h t m] at c
  · rfl

-- Following also checks quoted and ancestor text, so it passes no more than For You does.
theorem following_keywords_stricter (q : Query) (c : Cand) (ht : c.text ≠ "")
    (h : c ∈ (followingViewerMutedKeywordFilter.run q [c]).1) :
    c ∈ (viewerMutedKeywordFilter.run q [c]).1 := by
  simp only [followingViewerMutedKeywordFilter, viewerMutedKeywordFilter, gate, partition,
    List.mem_filter, List.mem_singleton, true_and] at *
  cases hk : q.mutedKeywords.isEmpty with
  | true => rfl
  | false =>
    rw [hk, List.filter_cons_of_pos (by simpa using ht), List.any_cons] at h
    cases hm : mutedText q c.text <;> simp_all

-- The two sensitive-content filters apply one rule. Either switch is enough.
theorem soft_nsfw_pair (q : Query) (xs : List Cand) :
    survivors [newUserSoftNsfwFilter, nonNsfwConsumerSoftNsfwFilter] q xs =
      if newUserSoftNsfwFilter.enable q || nonNsfwConsumerSoftNsfwFilter.enable q
      then xs.filter (!oonSoftNsfw ·) else xs := by
  simp only [survivors_cons, survivors_nil]
  cases newUserSoftNsfwFilter.enable q <;> cases nonNsfwConsumerSoftNsfwFilter.enable q <;>
    simp [newUserSoftNsfwFilter, nonNsfwConsumerSoftNsfwFilter, gate, partition]

-- They never run outside For You, or on a topic page.
theorem soft_nsfw_scope (q : Query) (h : q.requestType ≠ .forYou ∨ q.isTopic = true) :
    newUserSoftNsfwFilter.enable q = false ∧ nonNsfwConsumerSoftNsfwFilter.enable q = false := by
  unfold newUserSoftNsfwFilter nonNsfwConsumerSoftNsfwFilter gate
  rcases h with h | h <;> simp [h]

/-! ## Topics -/

theorem topics_need_labels (q : Query) (c : Cand) (h : c.topics.getD [] = []) :
    (q.isTopic = true → topicMatch q c = q.isBulkTopic) ∧ topicAllowed q c = false := by
  unfold topicMatch topicAllowed
  cases hc : c.topics with
  | none => cases q.isBulkTopic <;> simp
  | some ts => rw [hc] at h; simp at h; subst h; cases q.isBulkTopic <;> simp

-- Asking for a seventh topic lets unlabelled posts in.
theorem seventh_topic (c : Cand) (h : c.topics = none) (u : UInt64) (ts : List Int) (t : Int)
    (hs : ts.length = 6) :
    topicMatch {user := u, topics := ts} c = false ∧
    topicMatch {user := u, topics := t :: ts} c = true := by
  refine ⟨?_, ?_⟩ <;> unfold topicMatch <;> rw [h] <;> simp [Query.isBulkTopic, hs]

-- Snoozing topics removes every listed topic, everything its category covers,
-- and every post with no topic labels at all.
theorem snoozed_topics (q : Query) (c : Cand) (h : topicAllowed q c = true) :
    ∃ ts, c.topics = some ts ∧ ts ≠ [] ∧ ∀ t ∈ ts, t ∉ q.excludedTopics ∧ t ∉ expand q.excludedTopics := by
  unfold topicAllowed at h
  cases hc : c.topics with
  | none => rw [hc] at h; cases h
  | some ts =>
    rw [hc] at h
    cases ts with
    | nil => cases h
    | cons t ts =>
      refine ⟨_, rfl, by simp, fun s hs => ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false] at h
      have := h s hs
      simp only [List.contains_iff_mem, List.mem_append, not_or] at this
      exact ⟨this.2, this.1⟩

theorem topic_run_spec (q : Query) (xs : List Cand) :
    ∀ c ∈ (topicIdsFilter.run q xs).1,
      (q.isTopic = true → topicMatch q c = true) ∧ (q.hasExcluded = true → topicAllowed q c = true) := by
  intro c hc
  simp only [topicIdsFilter] at hc
  cases ht : q.isTopic <;> cases he : q.hasExcluded <;>
    simp [ht, he, partition] at hc ⊢
  · exact hc.2
  · exact hc.2
  · simp_all

-- Table checks: one row per topic, four umbrella rows without themselves, two-level parents.
theorem topic_tables :
    (Topic.table.map (·.1)).Nodup ∧ (Topic.table.all fun r => !r.2.isEmpty) = true ∧
    ((Topic.table.filter fun r => !r.2.contains r.1).map (·.1)) =
      [Topic.SCIENCE_TECHNOLOGY, Topic.ENTERTAINMENT, Topic.BUSINESS_FINANCE, Topic.SPORTS] ∧
    (Topic.parents.flatMap (·.2)).Nodup := by decide +kernel

-- The umbrella Sports row covers soccer. The separate xAI Sports topic does not.
theorem snoozing_sports (u i a : UInt64) :
    let soccer : Cand := {id := i, author := a, topics := some [Topic.XAI_SOCCER]}
    topicAllowed {user := u, excludedTopics := [Topic.SPORTS]} soccer = false ∧
    topicAllowed {user := u, excludedTopics := [Topic.XAI_SPORTS_REAL]} soccer = true := by
  constructor <;> simp only [topicAllowed] <;> decide +kernel

/-! ## Engagement floor -/

theorem engagement_scope (q : Query) (c : Cand) (h : c.inNetwork ≠ some false) :
    engagementOk q c = true := by simp [engagementOk, h]

theorem default_floor (q : Query) (h : q.p = {}) :
    conditions q = [⟨.fav, .perView, .ge, .fin 0.004⟩] := by
  unfold conditions; rw [h]; rfl

-- A nonempty list of malformed conditions disables the floor. It does not
-- fall back to the older single-metric switches.
theorem malformed_conditions (q : Query) (s : String) (ss : List String)
    (h : q.p.newUserMinEngagementFilterConditions = s :: ss)
    (hp : ∀ t ∈ s :: ss, Cond.parse q.x t = none) (c : Cand) : engagementOk q c = true := by
  have : conditions q = [] := by
    unfold conditions; rw [h]
    simpa [List.filterMap_eq_nil_iff] using hp
  simp [engagementOk, this]

-- Zero views fails every per-view condition, including "at most" conditions.
theorem zero_views (x : Ext) (c : Cand) (k : Cond) (n : Int) (hm : k.mode = .perView)
    (hv : c.views = some 0) (hk : k.metric ≠ .view) (hn : rawMetric c k.metric = some n) :
    satisfies x c k = false := by simp [satisfies, hn, hm, hk, hv]

theorem absent_counts_pass (x : Ext) (c : Cand) (k : Cond) (h : rawMetric c k.metric = none) :
    satisfies x c k = true := by simp [satisfies, h]

/-! ## Holdouts -/

theorem bucket_range (p v : UInt64) : (bucket p v).toNat < 100 := by
  unfold bucket
  simp only [UInt64.toNat_mod]
  exact Nat.mod_lt _ (by decide)

theorem holdout_zero (p v : UInt64) : heldOut p v 0 = false := by simp [heldOut]

theorem holdout_all (p v : UInt64) (n : Nat) (h : 100 ≤ n) : heldOut p v n = true := by
  have := bucket_range p v
  simp [heldOut]; omega

theorem holdout_mono (p v : UInt64) (m n : Nat) (h : m ≤ n) (k : heldOut p v m = true) :
    heldOut p v n = true := by simp [heldOut] at *; omega

-- Both holdouts hash the same post and viewer. Their removals nest, so the
-- pair removes the larger share and not an independent second sample.
theorem holdouts_nest (q : Query) (xs : List Cand) (h1 : inventoryHoldoutFilter.enable q = true)
    (h2 : favHoldoutFilter.enable q = true) :
    survivors [inventoryHoldoutFilter, favHoldoutFilter] q xs = xs.filter fun c =>
      !heldOut c.original q.user (max (inventoryPercent q.p c) (favPercent c.favs)) := by
  simp only [survivors_cons, survivors_nil, h1, h2, ite_true]
  simp only [inventoryHoldoutFilter, favHoldoutFilter, gate, partition, List.filter_filter, heldOut]
  refine List.filter_congr fun c _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem fav_percent_cap (f : Option Int) : favPercent f ≤ 15 := by
  unfold favPercent
  simp only
  split
  · omega
  · cases h : favSteps.find? (fun s => decide (f.getD 0 > s.1)) with
    | none => simp
    | some s =>
      have : ∀ s ∈ favSteps, s.2 ≤ 15 := by decide
      simpa using this s (List.mem_of_find?_eq_some h)

-- More likes never lowers the holdout percentage.
theorem fav_percent_mono (a b : Int) (h : a ≤ b) : favPercent (some a) ≤ favPercent (some b) := by
  have step (f : Int) (l : List (Int × Nat)) : ((l.find? (f > ·.1)).map (·.2)).getD 0 =
      l.foldr (fun s r => if f > s.1 then s.2 else r) 0 := by
    induction l with
    | nil => rfl
    | cons s l ih => by_cases c : f > s.1 <;> simp [c, ih]
  have mono (l : List (Int × Nat)) (hs : l.Pairwise fun s t => t.2 ≤ s.2) :
      ((l.find? (a > ·.1)).map (·.2)).getD 0 ≤ ((l.find? (b > ·.1)).map (·.2)).getD 0 := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.pairwise_cons] at hs
      by_cases ca : a > s.1
      · have cb : b > s.1 := by omega
        simp [ca, cb]
      · by_cases cb : b > s.1
        · simp only [List.find?_cons, ca, cb, decide_true, decide_false]
          cases h : l.find? (fun t => decide (a > t.1)) with
          | none => simp
          | some t => simpa using hs.1 t (List.mem_of_find?_eq_some h)
        · simpa [ca, cb] using ih hs.2
  unfold favPercent
  simp only [Option.getD_some]
  split
  · omega
  · rw [ite_eq_right (by omega)]
    exact mono favSteps (by decide)

/-! ## The pre-scoring pipeline -/

theorem conserves_key {key : Cand → α} (hk : SourceFree key) {f : PostFilter}
    (h : Conserves strip f) : Conserves key f := fun q xs => by
  have := (h q xs).map key
  rwa [map_key_strip hk, map_key_strip hk] at this

theorem topic_conserves : Conserves strip topicIdsFilter := fun q xs => by
  simp only [topicIdsFilter]
  refine List.Perm.map _ ?_
  cases q.isTopic <;> cases q.hasExcluded <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · simp
  · simpa using partition_perm (topicAllowed q) xs
  · exact partition_perm _ xs
  · have a := partition_perm (topicAllowed q) (partition (topicMatch q) xs).1
    have b := partition_perm (topicMatch q) xs
    refine List.Perm.trans ?_ ((a.append_right (partition (topicMatch q) xs).2).trans b)
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

theorem topic_in_order : InOrder strip topicIdsFilter := fun q xs => by
  simp only [topicIdsFilter]
  refine List.Sublist.map _ ?_
  cases q.isTopic <;> cases q.hasExcluded <;> simp [partition]

theorem phoenix_pre_conserves : ∀ f ∈ phoenixPre, Conserves strip f := by
  simp only [phoenixPre, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  case _ => exact fun _ xs => dedup_conserves _ xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun _ xs => dedup_conserves _ xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact topic_conserves
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun q xs => gate_conserves _ _ _ _ q xs
  case _ => exact fun _ xs => (walk_perm _ xs).map _

theorem phoenix_pre_in_order : ∀ f ∈ phoenixPre, InOrder strip f := by
  simp only [phoenixPre, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  case _ => exact fun _ xs => dedup_in_order id_free xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun _ xs => dedup_in_order original_free xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact topic_in_order
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun q xs => gate_in_order _ _ _ _ q xs
  case _ => exact fun _ xs => (walk_sublist _ xs).map _

-- Filtering before scoring edits nothing but source lists, and never reorders.
theorem phoenix_pre_sublist (q : Query) (xs : List Cand) :
    ((survivors phoenixPre q xs).map strip).Sublist (xs.map strip) :=
  runner_in_order strip phoenixPre q xs phoenix_pre_in_order

theorem member_guarantee (view : C → D) {fs : List (Filter Q C)} {f : Filter Q C} {q : Q}
    {xs : List C} (P : C → Prop) (hv : ∀ a b, view a = view b → P a → P b) (hm : f ∈ fs)
    (hc : ∀ g ∈ fs, Conserves view g) (on : f.enable q = true)
    (hf : ∀ ys, ∀ y ∈ (f.run q ys).1, P y) : ∀ y ∈ survivors fs q xs, P y := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  exact stage_guarantee view P hv (fun g hg => hc g (by simp [hg])) on hf

theorem gate_holds {view : Cand → D} {fs : List PostFilter} {n e k}
    (hm : gate n e k ∈ fs) (hc : ∀ g ∈ fs, Conserves view g) (q : Query) (xs : List Cand)
    (hs : ∀ a b, view a = view b → k q a = k q b) (on : e q = true) :
    ∀ y ∈ survivors fs q xs, k q y = true :=
  member_guarantee view (fun y => k q y = true) (fun a b h => by rw [hs a b h]; exact id)
    hm hc on fun ys y hy => gate_keeps n e k q ys y hy

theorem pre_gate {n e k} (hm : gate n e k ∈ phoenixPre) (hs : ∀ q, SourceFree (k q))
    (q : Query) (xs : List Cand) (on : e q = true) :
    ∀ y ∈ survivors phoenixPre q xs, k q y = true :=
  gate_holds hm phoenix_pre_conserves q xs (fun _ _ => (hs q).eq) on

-- Everything a candidate must satisfy to be scored.
structure Eligible (q : Query) (y : Cand) : Prop where
  author : y.author ≠ 0
  not_self : y.author ≠ q.user
  fresh : ∃ t, q.x.created y.id = some t ∧ t ≤ q.x.now ∧ q.x.now - t ≤ secs maxPostAgeSecs
  network : networkKind q y = true
  subscribed : subscribedOk q y = true
  unseen : unseen q y = true
  impressed : notImpressed q y = true
  served : previouslyServedPostsFilter.enable q = true → notServed q y = true
  words : q.mutedKeywords ≠ [] → mutedText q y.text = false
  social : socialOk q y = true
  video : q.excludeVideos = true → hasVideo y = false
  topic : q.isTopic = true → topicMatch q y = true
  snoozed : q.hasExcluded = true → topicAllowed q y = true
  sensitive : (newUserSoftNsfwFilter.enable q || nonNsfwConsumerSoftNsfwFilter.enable q) = true →
    oonSoftNsfw y = false
  engagement : newUserMinEngagementFilter.enable q = true → engagementOk q y = true
  inventory : inventoryHoldoutFilter.enable q = true →
    heldOut y.original q.user (inventoryPercent q.p y) = false
  favs : favHoldoutFilter.enable q = true → heldOut y.original q.user (favPercent y.favs) = false

-- Holds for every input list and every setting.
theorem phoenix_pre_contract (q : Query) (xs : List Cand) (y : Cand)
    (hy : y ∈ survivors phoenixPre q xs) : Eligible q y := by
  have mem {f : PostFilter} (h : f ∈ phoenixPre) := h
  have topic := member_guarantee strip (q := q) (xs := xs) (f := topicIdsFilter)
    (fun c => (q.isTopic = true → topicMatch q c = true) ∧
      (q.hasExcluded = true → topicAllowed q c = true))
    (fun a b h => by
      have e1 : topicMatch q a = topicMatch q b := SourceFree.eq (fun _ => rfl) h
      have e2 : topicAllowed q a = topicAllowed q b := SourceFree.eq (fun _ => rfl) h
      rw [e1, e2]; exact id)
    (by simp [phoenixPre]) phoenix_pre_conserves
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using pre_gate (mem (f := coreDataHydrationFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · simpa using pre_gate (mem (f := selfTweetFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · have := pre_gate (mem (f := ageFilter) (by simp [phoenixPre])) (fun _ _ => rfl) q xs rfl y hy
    unfold freshEnough at this
    cases h : q.x.created y.id with
    | none => rw [h] at this; cases this
    | some t => rw [h] at this; exact ⟨t, rfl, by simpa using this⟩
  · exact pre_gate (mem (f := oonRetweetReplyFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · exact pre_gate (mem (f := ineligibleSubscriptionFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · exact pre_gate (mem (f := previouslySeenPostsFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · exact pre_gate (mem (f := previouslySeenPostsBackupFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · exact fun on => pre_gate (mem (f := previouslyServedPostsFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs on y hy
  · intro h
    have := pre_gate (mem (f := viewerMutedKeywordFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
    simpa [h] using this
  · exact pre_gate (mem (f := authorSocialgraphFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs rfl y hy
  · intro on
    simpa using pre_gate (mem (f := videoFilter) (by simp [phoenixPre])) (fun _ _ => rfl) q xs on y hy
  · intro on
    exact (topic (by simp [topicIdsFilter, on]) (topic_run_spec q) y hy).1 on
  · intro on
    exact (topic (by simp [topicIdsFilter, on]) (topic_run_spec q) y hy).2 on
  · intro on
    rcases Bool.or_eq_true_iff.mp on with on | on
    · simpa using pre_gate (mem (f := newUserSoftNsfwFilter) (by simp [phoenixPre]))
        (fun _ _ => rfl) q xs on y hy
    · simpa using pre_gate (mem (f := nonNsfwConsumerSoftNsfwFilter) (by simp [phoenixPre]))
        (fun _ _ => rfl) q xs on y hy
  · exact fun on => pre_gate (mem (f := newUserMinEngagementFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs on y hy
  · intro on
    simpa using pre_gate (mem (f := inventoryHoldoutFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs on y hy
  · intro on
    simpa using pre_gate (mem (f := favHoldoutFilter) (by simp [phoenixPre]))
      (fun _ _ => rfl) q xs on y hy

-- No post ID and no original post ID reaches scoring twice.
theorem phoenix_pre_unique (q : Query) (xs : List Cand) :
    ((survivors phoenixPre q xs).map Cand.id).Nodup ∧
    ((survivors phoenixPre q xs).map Cand.original).Nodup := by
  have tail (n : Nat) {key : Cand → UInt64} (hk : SourceFree key) :
      ∀ f ∈ phoenixPre.drop n, Conserves key f :=
    fun f hf => conserves_key hk (phoenix_pre_conserves f (List.mem_of_mem_drop hf))
  constructor
  · rw [show phoenixPre = dropDuplicatesFilter :: phoenixPre.drop 1 from rfl, survivors_cons]
    exact survivors_nodup _ (tail 1 id_free) q _ (dedup_unique id_free xs)
  · rw [show phoenixPre = phoenixPre.take 9 ++ retweetDeduplicationFilter :: phoenixPre.drop 10
      from rfl, survivors_append, survivors_cons]
    exact survivors_nodup _ (tail 10 original_free) q _ (dedup_unique original_free _)

-- The budget is applied last, so no slot is spent on a post another filter removes.
theorem phoenix_pool_size (q : Query) (xs : List Cand)
    (h : fairShareRankingFilter.enable q = true) :
    (survivors phoenixPre q xs).length =
      min q.p.phoenixScoresResultSize (survivors (phoenixPre.take 21) q xs).length := by
  rw [show phoenixPre = phoenixPre.take 21 ++ [fairShareRankingFilter] from rfl,
    survivors_append, survivors_cons, h]
  exact fair_share_size _ _

/-! ## Order effects -/

theorem nodup_map_inj {key : C → α} {l : List C} (h : (l.map key).Nodup) {a b : C}
    (ha : a ∈ l) (hb : b ∈ l) (e : key a = key b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h.1
    · exact ih h.2 ha' hb'

theorem nodup_of_inj {key : C → α} {val : C → β} {l : List C} (h : (l.map val).Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) : (l.map key).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨fun k => ?_, ih h.2 fun a ha b hb =>
      inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp k
    have := inj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e
    exact h.1 (this ▸ List.mem_map_of_mem hy)

-- Candidates standing for their original post after duplicate removal.
def representatives (q : Query) (xs : List Cand) : List Cand :=
  firsts Cand.original [] (survivors (phoenixPre.take 9) q xs)

theorem survivors_represent (q : Query) (xs : List Cand) (y : Cand)
    (hy : y ∈ survivors phoenixPre q xs) : ∃ r ∈ representatives q xs, strip r = strip y := by
  rw [show phoenixPre = phoenixPre.take 9 ++ retweetDeduplicationFilter :: phoenixPre.drop 10
    from rfl, survivors_append, survivors_cons] at hy
  obtain ⟨x, hx, e⟩ := survivor_mem strip
    (fun f hf => phoenix_pre_conserves f (List.mem_of_mem_drop hf)) hy
  have : strip x ∈ (representatives q xs).map strip := by
    unfold representatives
    rw [← dedup_keeps_firsts original_free]
    exact List.mem_map_of_mem hx
  obtain ⟨r, hr, k⟩ := List.mem_map.mp this
  exact ⟨r, hr, k.trans e⟩

-- If the representative of an original post fails any later enabled gate, the
-- original is gone, no matter how many other copies would have passed.
theorem representative_decides (q : Query) (xs : List Cand) {n e k}
    (hm : gate n e k ∈ phoenixPre) (hs : ∀ q, SourceFree (k q)) (on : e q = true)
    (r : Cand) (hr : r ∈ representatives q xs) (fails : k q r = false) :
    ∀ y ∈ survivors phoenixPre q xs, y.original ≠ r.original := by
  intro y hy eq
  obtain ⟨s, hs', e⟩ := survivors_represent q xs y hy
  have key : s.original = r.original := (original_free.eq e).trans eq
  have : s = r := nodup_map_inj (firsts_spec Cand.original [] _).1 hs' hr key
  have pass := pre_gate hm hs q xs on y hy
  rw [← (hs q).eq e, this, fails] at pass
  cases pass

def nowNs : Nat := secs 1000
def demo : Query := {user := 9, muted := [2], x := {now := nowNs, created := fun _ => some 0}}
def followedOriginal : Cand := {id := 100, author := 1, inNetwork := some true}
def mutedRepost : Cand :=
  {id := 200, author := 2, inNetwork := some true, retweetOf := some 100, retweetUser := some 1}

-- All 22 filters at published defaults. Retrieval order decides the outcome.
theorem muted_repost_erases_original :
    (survivors phoenixPre demo [mutedRepost, followedOriginal]).map (·.id) = [] ∧
    (survivors phoenixPre demo [followedOriginal, mutedRepost]).map (·.id) = [100] ∧
    (survivors phoenixPre demo [followedOriginal]).map (·.id) = [100] := by decide +kernel

-- The Following path keeps native posts wherever the repost sits.
theorem following_keeps_original :
    (survivors reverseChronPre demo [mutedRepost, followedOriginal]).map (·.id) = [100] ∧
    (survivors reverseChronPre demo [followedOriginal, mutedRepost]).map (·.id) = [100] := by
  decide +kernel

/-! ## Published defaults -/

def phoenixDefault : List PostFilter := [
  dropDuplicatesFilter, coreDataHydrationFilter, ageFilter, selfTweetFilter,
  oonRetweetReplyFilter, oonNsfwSimclustersFilter, retweetDeduplicationFilter,
  ineligibleSubscriptionFilter, previouslySeenPostsFilter, previouslySeenPostsBackupFilter,
  previouslyServedPostsFilter, viewerMutedKeywordFilter, authorSocialgraphFilter, videoFilter,
  topicIdsFilter, fairShareRankingFilter]

-- Six of the 22 filters are off at the published defaults.
theorem default_pipeline (q : Query) (h : q.p = {}) (xs : List Cand) :
    survivors phoenixPre q xs = survivors phoenixDefault q xs := by
  have h1 : zeroFavCodivertFilter.enable q = false := by simp [zeroFavCodivertFilter, gate, h]
  have h2 : newUserSoftNsfwFilter.enable q = false := by simp [newUserSoftNsfwFilter, gate, h]
  have h3 : nonNsfwConsumerSoftNsfwFilter.enable q = false := by
    simp [nonNsfwConsumerSoftNsfwFilter, gate, h]
  have h4 : newUserMinEngagementFilter.enable q = false := by
    simp [newUserMinEngagementFilter, gate, h]
  have h5 : inventoryHoldoutFilter.enable q = false := by simp [inventoryHoldoutFilter, gate, h]
  have h6 : favHoldoutFilter.enable q = false := by simp [favHoldoutFilter, gate, h]
  simp only [phoenixPre, phoenixDefault, survivors_cons, h1, h2, h3, h4, h5, h6,
    Bool.false_eq_true, ite_false]

-- Default pool: at most 2,800 candidates when ranking runs without a cache.
theorem default_pool_limit (q : Query) (h : q.p = {}) (hc : q.hasCached = false)
    (hs : q.hasSequence = true) (hk : q.rankerKilled = false) (xs : List Cand) :
    (survivors phoenixPre q xs).length ≤ 2800 := by
  rw [phoenix_pool_size q xs (by simp [fairShareRankingFilter, h, hc, hs, hk]), h]
  exact Nat.min_le_left _ _

-- With cached posts, no history or the kill switch, nothing is allocated.
theorem allocation_bypassed (q : Query)
    (h : q.hasCached = true ∨ q.hasSequence = false ∨ q.rankerKilled = true) (xs : List Cand) :
    survivors phoenixPre q xs = survivors (phoenixPre.take 21) q xs := by
  have split : survivors phoenixPre q xs =
      survivors [fairShareRankingFilter] q (survivors (phoenixPre.take 21) q xs) := by
    rw [← survivors_append]; rfl
  rw [split, survivors_cons]
  have : fairShareRankingFilter.enable q = false := by
    rcases h with h | h | h <;> simp [fairShareRankingFilter, h]
  simp [this]

/-! ## After selection -/

theorem conserves_view (view : C → D) {f : Filter Q C} (h : Conserves id f) : Conserves view f :=
  fun q xs => by simpa using (h q xs).map view

theorem carousel_conserves : Conserves id videoCarouselFilter := fun q xs => by
  refine List.Perm.map id ?_
  have base := partition_perm (·.carouselExtra) xs
  simp only [partition] at base
  simp only [videoCarouselFilter, carouselParts]
  split
  · refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
    rw [← List.append_assoc]
    refine (List.Perm.append_right _ ?_).trans (List.perm_append_comm.trans base)
    exact List.perm_append_comm.trans (by
      simpa using List.filter_append_perm (showsVideo _) (xs.filter (!·.carouselExtra)))
  · exact List.perm_append_comm.trans base

theorem phoenix_post_conserves : ∀ f ∈ phoenixPost, Conserves id f := by
  simp only [phoenixPost, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl | rfl | rfl)
  · exact gate_conserves _ _ _ _
  · exact gate_conserves _ _ _ _
  · exact gate_conserves _ _ _ _
  · exact fun q xs => (conversation_contract q xs).2.1.map id
  · exact carousel_conserves

-- When the carousel is active no carousel-only candidate stays in the main list.
theorem carousel_hides_extras (q : Query) (xs : List Cand) :
    ∀ y ∈ (videoCarouselFilter.run q xs).1, y.carouselExtra = false := by
  intro y hy
  simp only [videoCarouselFilter, carouselParts] at hy
  split at hy <;> simp_all

-- By default the carousel never takes a post out of the main list.
theorem carousel_default_keeps (q : Query) (h : q.p.enableVideoCarouselTakeFromFeed = false)
    (xs : List Cand) : (videoCarouselFilter.run q xs).1 = xs.filter (!·.carouselExtra) := by
  simp [videoCarouselFilter, carouselParts, h]

theorem take_distinct_size (q : Query) (above picked vs : List Cand) (h : picked.length ≤ 5) :
    (takeDistinct q above picked vs).length ≤ 5 := by
  induction vs generalizing picked with
  | nil => exact h
  | cons v vs ih =>
    unfold takeDistinct
    split
    · exact h
    · split
      · exact ih _ (by simp; omega)
      · exact ih _ h

theorem select_videos_size (q : Query) (above pool : List Cand) :
    selectVideos q above pool = [] ∨
      (3 ≤ (selectVideos q above pool).length ∧ (selectVideos q above pool).length ≤ 5) := by
  simp only [selectVideos]
  split
  · exact .inl rfl
  · next h => exact .inr ⟨by omega, take_distinct_size _ _ _ _ (by simp)⟩

-- The carousel is empty or holds three to five videos.
theorem carousel_size (q : Query) (xs : List Cand) :
    carousel q xs = [] ∨ (3 ≤ (carousel q xs).length ∧ (carousel q xs).length ≤ 5) :=
  select_videos_size ..

theorem take_distinct_inv (q : Query) (above : List Cand) (P : Cand → Prop) (R : Cand → Cand → Prop)
    (hr : ∀ picked v, distinctFrom q above picked v = true → ∀ w ∈ picked, R w v)
    (vs picked : List Cand) (hv : ∀ v ∈ vs, distinctFrom q above [] v = true → P v)
    (hm : ∀ picked v, distinctFrom q above picked v = true → distinctFrom q above [] v = true)
    (h : (∀ w ∈ picked, P w) ∧ picked.Pairwise R) :
    (∀ w ∈ takeDistinct q above picked vs, P w) ∧ (takeDistinct q above picked vs).Pairwise R := by
  induction vs generalizing picked with
  | nil => exact h
  | cons v vs ih =>
    have hv' := fun u hu => hv u (List.mem_cons_of_mem _ hu)
    unfold takeDistinct
    split
    · exact h
    · split
      · next d =>
        refine ih _ hv' ⟨?_, ?_⟩
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact h.1 w hw
          · rw [List.mem_singleton.mp hw]; exact hv v List.mem_cons_self (hm _ _ d)
        · rw [List.pairwise_append]
          exact ⟨h.2, List.pairwise_singleton .., fun a ha b hb => by
            rw [List.mem_singleton.mp hb]; exact hr _ _ d a ha⟩
      · exact ih _ hv' h

theorem distinct_mono (q : Query) (above picked : List Cand) (v : Cand)
    (h : distinctFrom q above picked v = true) : distinctFrom q above [] v = true := by
  unfold distinctFrom at *
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩ := h
  have e1 : v.mediaId.any (fun m => above.any (·.mediaId == some m)) = false := by
    cases hm : v.mediaId with
    | none => rfl
    | some m =>
      rw [hm, Option.any_some, List.any_append, Bool.or_eq_false_iff] at h1
      exact h1.1
  have e2 : (hashes v).any (fun h => above.any (hashes · |>.contains h)) = false := by
    rw [List.any_eq_false] at h2 ⊢
    intro s hs
    have := h2 s hs
    rw [List.any_append, Bool.or_eq_true, not_or] at this
    exact this.1
  simp only [e1, e2, List.append_nil, List.any_nil, Bool.and_false, Bool.not_false,
    Bool.and_true]
  cases semanticPrefix q.p.videoCarouselSemanticIdDedupeLevels v <;> rfl

-- Carousel videos share no media with each other or with the main posts above.
-- With author deduplication on they also have different original authors.
theorem carousel_distinct (q : Query) (above pool : List Cand) :
    let r := selectVideos q above pool
    (∀ v ∈ r, ∀ m, v.mediaId = some m → ∀ a ∈ above, a.mediaId ≠ some m) ∧
    r.Pairwise (fun a b => (∀ m, b.mediaId = some m → a.mediaId ≠ some m) ∧
      (∀ h ∈ hashes b, h ∉ hashes a) ∧
      (q.p.enableVideoCarouselAuthorDedupe = true → a.originalAuthor ≠ b.originalAuthor)) := by
  have key := take_distinct_inv q above
    (fun v => ∀ m, v.mediaId = some m → ∀ a ∈ above, a.mediaId ≠ some m)
    (fun a b => (∀ m, b.mediaId = some m → a.mediaId ≠ some m) ∧
      (∀ h ∈ hashes b, h ∉ hashes a) ∧
      (q.p.enableVideoCarouselAuthorDedupe = true → a.originalAuthor ≠ b.originalAuthor))
    (by
      intro picked v h w hw
      unfold distinctFrom at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := h
      refine ⟨fun m hm e => ?_, fun s hs c => ?_, fun on e => ?_⟩
      · rw [hm] at h1
        simp only [Option.any_some, List.any_eq_false] at h1
        exact h1 w (List.mem_append_right _ hw) (by simp [e])
      · simp only [List.any_eq_false] at h2
        exact h2 s hs (List.any_eq_true.mpr
          ⟨w, List.mem_append_right _ hw, by simpa using c⟩)
      · rw [on] at h3
        simp only [Bool.true_and, List.any_eq_false] at h3
        exact h3 w hw (by simp [e]))
    (q.x.rankVideos (pool.filter carouselShape)) []
    (by
      intro v _ h m hm a ha e
      unfold distinctFrom at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have h1 := h.1.1.1.1
      rw [hm] at h1
      simp only [Option.any_some, List.any_eq_false] at h1
      exact h1 a (List.mem_append_left _ ha) (by simp [e]))
    (distinct_mono q above) (by simp)
  simp only [selectVideos]
  split
  · simp
  · exact key

structure Shown (q : Query) (y : Cand) : Prop where
  visible : visible y = true
  ancillary : y.dropAncillary ≠ some true
  video : q.excludeVideos = true → y.ancestorVideo ≠ some true
  extra : carouselEnabled q = true → y.carouselExtra = false

theorem phoenix_post_contract (q : Query) (xs : List Cand) :
    (∀ y ∈ survivors phoenixPost q xs, Shown q y) ∧
    ((survivors phoenixPost q xs).map conversationId).Nodup := by
  have pass {n e k} (hm : gate n e k ∈ phoenixPost) (on : e q = true) :=
    gate_holds hm phoenix_post_conserves q xs (fun a b (h : a = b) => by rw [h]) on
  refine ⟨fun y hy => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact pass (n := "VFFilter") (e := fun _ => true) (k := fun _ => visible)
      (by simp [phoenixPost, vfFilter]) rfl y hy
  · have := pass (n := "AncillaryVFFilter") (e := fun _ => true)
      (k := fun _ c => !c.dropAncillary.getD false) (by simp [phoenixPost, ancillaryVFFilter]) rfl y hy
    intro h; simp [h] at this
  · intro on
    simpa using pass (n := "AncestorVideoFilter") (e := (·.excludeVideos))
      (k := fun _ c => c.ancestorVideo != some true) (by simp [phoenixPost, ancestorVideoFilter]) on y hy
  · intro on
    exact member_guarantee id (f := videoCarouselFilter) (fun y => y.carouselExtra = false)
      (fun a b (h : a = b) => by rw [h]; exact id) (by simp [phoenixPost]) phoenix_post_conserves on
      (carousel_hides_extras q) y hy
  · rw [show phoenixPost = [vfFilter, ancillaryVFFilter, ancestorVideoFilter] ++
      dedupConversationFilter :: [videoCarouselFilter] from rfl, survivors_append, survivors_cons]
    refine survivors_nodup conversationId (fun f hf => ?_) q _ (conversation_contract q _).1
    exact conserves_view _ (phoenix_post_conserves f (by simp_all [phoenixPost]))

/-! ## The whole scored-posts pipeline -/

-- Hides the fields that scorers, selection and post-selection hydrators write.
-- PhoenixScorer replaces `openScore`, so a view that kept it would make
-- `Selects settled` false on the published path (FilterComposition.settled_view_fails).
def settled (c : Cand) : Cand := {c with
  sources := [], score := none, openScore := none, visibility := none, dropAncillary := none, ancestorVideo := none,
  brand := none, labels := [], aspect := none, mediaId := none, md5 := none, carouselExtra := false}

-- Scoring, selection and late hydration may reorder, drop and annotate candidates.
def Selects (view : C → D) (mid : List C → List C) : Prop :=
  ∀ xs, ∃ rest, ((mid xs ++ rest).map view).Perm (xs.map view)

theorem Selects.mem {view : C → D} {mid} (h : Selects view mid) {xs y} (hy : y ∈ mid xs) :
    ∃ x ∈ xs, view x = view y := by
  obtain ⟨rest, p⟩ := h xs
  simpa using p.mem_iff.mp (List.mem_map_of_mem (f := view) (List.mem_append_left _ hy))

theorem Selects.nodup {view : C → D} {mid} (h : Selects view mid) {xs}
    (hn : (xs.map view).Nodup) : ((mid xs).map view).Nodup := by
  obtain ⟨rest, p⟩ := h xs
  have := p.nodup_iff.mpr hn
  rw [List.map_append] at this
  exact (List.nodup_append.mp this).1

theorem Selects.key {view : C → D} {mid} (h : Selects view mid) (key : D → E) :
    Selects (key ∘ view) mid := fun xs => by
  obtain ⟨rest, p⟩ := h xs
  exact ⟨rest, by simpa [List.map_map] using p.map key⟩

theorem execute_mem {pre post : List (Filter Q C)} {size mid q xs} {y : C}
    (hp : ∀ f ∈ post, Conserves id f) (hy : y ∈ execute pre post size mid q xs) :
    y ∈ survivors post q (mid (survivors pre q xs)) ∧ y ∈ mid (survivors pre q xs) := by
  have h := List.mem_of_mem_take hy
  obtain ⟨x, hx, e⟩ := survivor_mem id hp h
  exact ⟨h, (show x = y from e) ▸ hx⟩

-- Every returned item is an input item, up to what `view` hides.
theorem execute_source {view : C → D} {pre post : List (Filter Q C)} {size mid q xs} {y : C}
    (hq : ∀ f ∈ pre, Conserves id f) (hp : ∀ f ∈ post, Conserves id f) (hm : Selects view mid)
    (hy : y ∈ execute pre post size mid q xs) : ∃ x ∈ xs, view x = view y := by
  obtain ⟨x, hx, e⟩ := hm.mem (execute_mem hp hy).2
  obtain ⟨w, hw, rfl⟩ := survivor_mem id hq hx
  exact ⟨w, hw, e⟩

theorem execute_nodup {pre post : List (Filter Q C)} {size mid q xs} (key : C → D)
    (hp : ∀ f ∈ post, Conserves id f) (hm : Selects key mid)
    (hn : ((survivors pre q xs).map key).Nodup) :
    ((execute pre post size mid q xs).map key).Nodup := by
  have := survivors_nodup key (fun f hf => conserves_view key (hp f hf)) q _ (hm.nodup hn)
  exact List.Nodup.sublist ((List.take_sublist ..).map key) this

theorem eligible_settled (q : Query) (a b : Cand) (e : settled a = settled b)
    (h : Eligible q a) : Eligible q b := by
  have flip (c : Cand) : Eligible q (settled c) ↔ Eligible q c :=
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r⟩ =>
      ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r⟩ =>
      ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r⟩⟩
  exact (flip b).mp (e ▸ (flip a).mpr h)

-- For You, Ranked Following and Scored Posts, from retrieval to the scored list.
-- Holds for every candidate list, setting, service answer, ranking and budget.
theorem scored_posts_contract (q : Query) (xs : List Cand) (size : Nat)
    (mid : List Cand → List Cand) (hm : Selects settled mid) :
    let out := execute phoenixPre phoenixPost size mid q xs
    out.length ≤ size ∧ (out.map Cand.id).Nodup ∧ (out.map Cand.original).Nodup ∧
    (out.map conversationId).Nodup ∧
    ∀ y ∈ out, Eligible q y ∧ Shown q y ∧ ∃ x ∈ xs, settled x = settled y := by
  refine ⟨by simp [execute]; omega, ?_, ?_, ?_, fun y hy => ?_⟩
  · exact execute_nodup Cand.id phoenix_post_conserves (hm.key Cand.id) (phoenix_pre_unique q xs).1
  · exact execute_nodup Cand.original phoenix_post_conserves (hm.key Cand.original)
      (phoenix_pre_unique q xs).2
  · exact List.Nodup.sublist ((List.take_sublist ..).map _) (phoenix_post_contract q _).2
  · obtain ⟨h1, h2⟩ := execute_mem phoenix_post_conserves hy
    obtain ⟨x, hx, e⟩ := hm.mem h2
    obtain ⟨w, hw, e'⟩ := survivor_mem strip phoenix_pre_conserves hx
    refine ⟨eligible_settled q x y e (phoenix_pre_contract q xs x hx),
      (phoenix_post_contract q _).1 y h1, w, hw, ?_⟩
    exact (congrArg settled e').trans e

/-! ## Following -/

-- Native posts always stay, wherever reposts of them appear.
theorem following_native_kept (q : Query) (xs : List Cand) (c : Cand) (hc : c ∈ xs)
    (h : c.retweetOf = none) : c ∈ (followingRetweetDeduplicationFilter.run q xs).1 := by
  simp only [followingRetweetDeduplicationFilter, partition, List.mem_filter]
  refine ⟨hc, ?_⟩
  simp only [List.contains_iff_mem, List.mem_append]
  exact .inl (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [h]⟩, rfl⟩)

theorem retweet_ids_mem (seen : List UInt64) (rs : List Cand) :
    ∀ i ∈ retweetIds seen rs, i ∈ rs.map Cand.id := by
  induction rs generalizing seen with
  | nil => simp [retweetIds]
  | cons r rs ih =>
    intro i hi
    unfold retweetIds at hi
    split at hi
    · exact List.mem_cons_of_mem _ (ih _ _ hi)
    · split at hi
      · exact List.mem_cons_of_mem _ (ih _ _ hi)
      · rcases List.mem_cons.mp hi with rfl | hi
        · simp
        · exact List.mem_cons_of_mem _ (ih _ _ hi)

theorem retweet_ids_spec (rs : List Cand) (seen : List UInt64) (hn : (rs.map Cand.id).Nodup)
    (c : Cand) (hc : c ∈ rs) (s : UInt64) (hs : c.retweetOf = some s)
    (hi : c.id ∈ retweetIds seen rs) :
    s ∉ seen ∧ ∀ d ∈ rs, d.retweetOf = some s → d.id ∈ retweetIds seen rs → d = c := by
  induction rs generalizing seen c with
  | nil => cases hc
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have fresh {seen'} (h : r.id ∈ retweetIds seen' rs) : False :=
      hn.1 (retweet_ids_mem seen' rs _ h)
    have apart {e : Cand} (h : e ∈ rs) : e.id ≠ r.id :=
      fun x => hn.1 (x ▸ List.mem_map_of_mem h)
    unfold retweetIds at hi ⊢
    cases ht : r.retweetOf with
    | none =>
      simp only [ht] at hi ⊢
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [ht] at hs; cases hs
      · have := ih seen hn.2 c hc hs hi
        refine ⟨this.1, fun d hd h1 h2 => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · rw [ht] at h1; cases h1
        · exact this.2 d hd h1 h2
    | some t =>
      simp only [ht] at hi ⊢
      by_cases hseen : (seen.contains r.id || seen.contains t) = true
      · rw [ite_eq_left hseen] at hi ⊢
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (fresh hi).elim
        · have := ih seen hn.2 c hc hs hi
          refine ⟨this.1, fun d hd h1 h2 => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (fresh h2).elim
          · exact this.2 d hd h1 h2
      · rw [ite_eq_right hseen] at hi ⊢
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hseen
        rcases List.mem_cons.mp hc with rfl | hc
        · have : t = s := Option.some.inj (ht.symm.trans hs)
          subst this
          refine ⟨hseen.2, fun d hd h1 h2 => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · rfl
          · have h2 := (List.mem_cons.mp h2).resolve_left (apart hd)
            exact absurd (by simp) (ih _ hn.2 d hd h1 h2).1
        · have hi := (List.mem_cons.mp hi).resolve_left (apart hc)
          have := ih _ hn.2 c hc hs hi
          simp only [List.mem_cons, not_or] at this
          refine ⟨this.1.2.2, fun d hd h1 h2 => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact absurd (Option.some.inj (h1.symm.trans ht)) this.1.2.1
          · exact this.2 d hd h1 ((List.mem_cons.mp h2).resolve_left (apart hd))

-- With distinct post IDs each original appears at most once: as itself, or as
-- one repost when the original is absent.
theorem following_reposts (q : Query) (xs : List Cand) (hn : (xs.map Cand.id).Nodup)
    (c : Cand) (hc : c ∈ (followingRetweetDeduplicationFilter.run q xs).1) (s : UInt64)
    (hs : c.retweetOf = some s) :
    s ∉ nativeIds xs ∧
    ∀ d ∈ (followingRetweetDeduplicationFilter.run q xs).1, d.retweetOf = some s → d = c := by
  have kept (d : Cand) (s : UInt64) (hd : d ∈ (followingRetweetDeduplicationFilter.run q xs).1)
      (h : d.retweetOf = some s) : d ∈ xs ∧ d.id ∈ retweetIds (nativeIds xs) xs := by
    simp only [followingRetweetDeduplicationFilter, partition, List.mem_filter,
      List.contains_iff_mem, List.mem_append] at hd
    refine ⟨hd.1, hd.2.resolve_left fun k => ?_⟩
    obtain ⟨e, he, i⟩ := List.mem_map.mp k
    rw [List.mem_filter] at he
    have : e = d := nodup_map_inj hn he.1 hd.1 i
    rw [this, h] at he
    simp at he
  have a := kept c s hc hs
  have := retweet_ids_spec xs _ hn c a.1 s hs a.2
  exact ⟨this.1, fun d hd h => this.2 d (kept d s hd h).1 h (kept d s hd h).2⟩

-- The pass matches on IDs, so a repeated native ID is kept twice.
theorem following_repeats_native (c : Cand) (q : Query) (h : c.retweetOf = none) :
    (followingRetweetDeduplicationFilter.run q [c, c]).1 = [c, c] := by
  simp [followingRetweetDeduplicationFilter, partition, nativeIds, h]

theorem following_dedup_conserves : Conserves id followingRetweetDeduplicationFilter :=
  fun _ xs => (partition_perm _ xs).map id

theorem reverse_pre_conserves : ∀ f ∈ reverseChronPre, Conserves id f := by
  simp only [reverseChronPre, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl)
  · exact following_dedup_conserves
  · exact gate_conserves _ _ _ _
  · exact gate_conserves _ _ _ _

theorem reverse_post_conserves : ∀ f ∈ reverseChronPost, Conserves id f := by
  simp only [reverseChronPost, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl) <;> exact gate_conserves _ _ _ _

-- Hides what late hydration writes on the Following path. That includes the
-- two "blocks the viewer" answers, so the block filter runs after selection there.
def followingView (c : Cand) : Cand := {c with
  visibility := none, dropAncillary := none, brand := none, labels := [], score := none,
  authorBlocksViewer := none, quotedBlocksViewer := none}

def wordsOf (c : Cand) : List String := c.text :: (c.quotedText.toList ++ c.ancestorTexts)

-- Following has no age, seen, served, network, topic or subscription filter.
-- These are the filters it does have, for any input.
theorem following_posts_contract (q : Query) (xs : List Cand) (size : Nat)
    (mid : List Cand → List Cand) (hm : Selects followingView mid) :
    let out := execute reverseChronPre reverseChronPost size mid q xs
    out.length ≤ size ∧
    (∀ y ∈ out, replyChainOk q y = true ∧ socialOk q y = true ∧ visible y = true ∧
      y.dropAncillary ≠ some true ∧
      (q.mutedKeywords ≠ [] → ∀ t ∈ y.text :: (y.quotedText.toList ++ y.ancestorTexts),
        t ≠ "" → mutedText q t = false)) ∧
    ((xs.map Cand.id).Nodup → (out.map Cand.id).Nodup ∧ (out.map Cand.original).Nodup) := by
  have pre {n e k} (hg : gate n e k ∈ reverseChronPre) (on : e q = true) :=
    gate_holds hg reverse_pre_conserves q xs (fun a b (h : a = b) => by rw [h]) on
  have post {n e k} (ys) (hg : gate n e k ∈ reverseChronPost) (on : e q = true) :=
    gate_holds hg reverse_post_conserves q ys (fun a b (h : a = b) => by rw [h]) on
  refine ⟨by simp [execute]; omega, fun y hy => ?_, fun hn => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := execute_mem reverse_post_conserves hy
    obtain ⟨x, hx, e⟩ := hm.mem h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := pre (n := "SelfReplyChainFilter") (e := fun _ => true) (k := replyChainOk)
        (by simp [reverseChronPre, selfReplyChainFilter]) rfl x hx
      rw [← this]; exact (congrArg (replyChainOk q) e).symm
    · exact post (n := "AuthorSocialgraphFilter") (e := fun _ => true) (k := socialOk) _
        (by simp [reverseChronPost, authorSocialgraphFilter]) rfl y h1
    · exact post (n := "VFFilter") (e := fun _ => true) (k := fun _ => visible) _
        (by simp [reverseChronPost, vfFilter]) rfl y h1
    · have := post (n := "AncillaryVFFilter") (e := fun _ => true)
        (k := fun _ c => !c.dropAncillary.getD false) _
        (by simp [reverseChronPost, ancillaryVFFilter]) rfl y h1
      intro h; simp [h] at this
    · intro on t ht hne
      have := pre (n := "FollowingViewerMutedKeywordFilter") (e := fun _ => true)
        (k := fun q c => q.mutedKeywords.isEmpty ||
          !((c.text :: (c.quotedText.toList ++ c.ancestorTexts)).filter (· != "")).any (mutedText q))
        (by simp [reverseChronPre, followingViewerMutedKeywordFilter]) rfl x hx
      have e1 : x.text :: (x.quotedText.toList ++ x.ancestorTexts) =
          y.text :: (y.quotedText.toList ++ y.ancestorTexts) :=
        show wordsOf (followingView x) = wordsOf (followingView y) by rw [e]
      rw [e1, show q.mutedKeywords.isEmpty = false by simpa using on, Bool.false_or,
        Bool.not_eq_true', List.any_eq_false] at this
      simpa using this t (List.mem_filter.mpr ⟨ht, by simpa using hne⟩)
  · exact execute_nodup Cand.id reverse_post_conserves (hm.key Cand.id)
      (survivors_nodup _ (fun f hf => conserves_view _ (reverse_pre_conserves f hf)) q xs hn)
  · refine execute_nodup Cand.original reverse_post_conserves (hm.key Cand.original) ?_
    rw [reverseChronPre, survivors_cons]
    refine survivors_nodup _ (fun f hf => conserves_view _ (reverse_pre_conserves f
      (List.mem_cons_of_mem _ hf))) q _ ?_
    simp only [followingRetweetDeduplicationFilter, ite_true]
    have hk : ((followingRetweetDeduplicationFilter.run q xs).1.map Cand.id).Nodup :=
      List.Nodup.sublist ((List.filter_sublist).map _) hn
    refine nodup_of_inj hk fun a ha b hb eq => ?_
    have nat {c : Cand} (hc : c ∈ (followingRetweetDeduplicationFilter.run q xs).1)
        (h : c.retweetOf = none) : c.id ∈ nativeIds xs :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1, by simp [h]⟩, rfl⟩
    have inx {c : Cand} (hc : c ∈ (followingRetweetDeduplicationFilter.run q xs).1) : c ∈ xs :=
      (List.mem_filter.mp hc).1
    unfold Cand.original at eq
    cases h1 : a.retweetOf with
    | none =>
      cases h2 : b.retweetOf with
      | none => rw [h1, h2] at eq; exact nodup_map_inj hn (inx ha) (inx hb) eq
      | some s =>
        rw [h1, h2] at eq
        exact absurd ((show a.id = s from eq) ▸ nat ha h1) (following_reposts q xs hn b hb s h2).1
    | some t =>
      cases h2 : b.retweetOf with
      | none =>
        rw [h1, h2] at eq
        exact absurd ((show t = b.id from eq) ▸ nat hb h2) (following_reposts q xs hn a ha t h1).1
      | some s =>
        rw [h1, h2] at eq
        exact (following_reposts q xs hn b hb s h2).2 a ha (h1.trans (congrArg some eq))

/-! ## Phoenix Scores -/

theorem phoenix_scores_pre_conserves : ∀ f ∈ phoenixScoresPre, Conserves id f := by
  simp only [phoenixScoresPre, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl)
  · exact gate_conserves _ _ _ _
  · exact fun _ xs => (walk_perm _ xs).map id

theorem phoenix_scores_post_conserves : ∀ f ∈ phoenixScoresPost, Conserves id f := by
  simp only [phoenixScoresPost, List.mem_singleton]
  rintro f rfl _ xs
  simp [resultSizeFilter]

-- This path checks one gate and a budget. Age, blocks, mutes, visibility and
-- duplicates are left to its caller.
theorem phoenix_scores_contract (q : Query) (xs : List Cand) (size : Nat)
    (mid : List Cand → List Cand) (hm : Selects settled mid) :
    let out := execute phoenixScoresPre phoenixScoresPost size mid q xs
    out.length ≤ min size q.p.phoenixScoresResultSize ∧ ∀ y ∈ out, y.author ≠ 0 := by
  refine ⟨by simp [execute, phoenixScoresPost, survivors_cons, survivors_nil, resultSizeFilter]; omega,
    fun y hy => ?_⟩
  obtain ⟨x, hx, e⟩ := hm.mem (execute_mem phoenix_scores_post_conserves hy).2
  have := gate_holds (n := "CoreDataHydrationFilter") (e := fun _ => true)
    (k := fun _ c => c.author != 0) (by simp [phoenixScoresPre, coreDataHydrationFilter])
    phoenix_scores_pre_conserves q xs
    (fun a b (h : a = b) => by rw [h]) rfl x hx
  have ea : x.author = y.author := show (settled x).author = (settled y).author by rw [e]
  simpa [ea] using this

-- Duplicates and self-authored posts pass through it.
theorem phoenix_scores_repeats (q : Query) (c : Cand) (ha : c.author = q.user) (hu : q.user ≠ 0)
    (hs : fairShareRankingFilter.enable q = false) :
    survivors phoenixScoresPre q [c, c] = [c, c] := by
  simp only [phoenixScoresPre, survivors_cons, survivors_nil, hs]
  simp [coreDataHydrationFilter, gate, partition, ha, hu]

-- After fair-share allocation the final size filter has nothing left to do.
theorem size_filter_redundant (q : Query) (xs : List Cand)
    (h : fairShareRankingFilter.enable q = true) :
    survivors phoenixScoresPost q (survivors phoenixScoresPre q xs) =
      survivors phoenixScoresPre q xs := by
  rw [phoenixScoresPre, phoenixScoresPost, survivors_cons, survivors_cons, survivors_cons, h]
  exact List.take_of_length_le (Nat.le_trans (Nat.le_of_eq (fair_share_size ..)) (Nat.min_le_left ..))

/-! ## The undeclared author filter -/

-- Nothing runs this file. If wired in, it would keep one popular-topic post per
-- known author and never touch other sources.
theorem topic_author_unique (seen : List UInt64) (cs : List Cand) :
    let known := (topicAuthorLoop seen cs).1.filter fun c =>
      c.served == some .popularTopics && c.author != 0
    (known.map Cand.author).Nodup ∧ ∀ c ∈ known, c.author ∉ seen := by
  induction cs generalizing seen with
  | nil => simp [topicAuthorLoop]
  | cons c cs ih =>
    unfold topicAuthorLoop
    split
    · next h =>
      have : (c.served == some .popularTopics && c.author != 0) = false := by
        simp only [bne, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
        rcases h with h | h <;> simp [h]
      simp only [List.filter_cons, this, Bool.false_eq_true, ite_false]
      exact ih seen
    · next h =>
      split
      · exact ih seen
      · next hs =>
        have : (c.served == some .popularTopics && c.author != 0) = true := by
          simp only [bne, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            Bool.not_eq_true] at h ⊢
          simp [h]
        simp only [List.filter_cons, this, ite_true, List.map_cons, List.nodup_cons]
        have r := ih (c.author :: seen)
        refine ⟨⟨fun k => ?_, r.1⟩, fun d hd => ?_⟩
        · obtain ⟨d, hd, e⟩ := List.mem_map.mp k
          exact r.2 d hd (by simp [e])
        · rcases List.mem_cons.mp hd with rfl | hd
          · simpa using hs
          · exact fun k => r.2 d hd (List.mem_cons_of_mem _ k)

/-! ## The assembled feed -/

def posts (xs : List Item) : List FPost := xs.filterMap Item.post?
def adsOf (xs : List Item) : List Item := xs.filter Item.isAd

-- An ad is removed exactly when its author wrote, was reposted in, or is an
-- ancestor author of an organic post. Posts and other items always stay.
theorem same_author_ads (q : Query) (xs : List Item) (i : Item) :
    i ∈ (organicSameAuthorAdFilter.run q xs).1 ↔ i ∈ xs ∧
      ∀ a, i = .ad a → 0 ≤ a.author → a.author.toUInt64 ∉ organicAuthors xs := by
  simp only [organicSameAuthorAdFilter, partition, List.mem_filter]
  refine and_congr_right fun _ => ?_
  cases i with
  | post p => simp [adAuthorFresh]
  | other n => simp [adAuthorFresh]
  | ad a =>
    simp only [adAuthorFresh, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Item.ad.injEq, forall_eq']
    rw [← Int64.not_lt, List.contains_eq_mem, decide_eq_false_iff_not]
    by_cases h : a.author < 0 <;> simp [h]

theorem push_dedup (q : Query) (p : UInt64) (h : q.pushToHome = some p) (xs : List Item)
    (r : FPost) (hr : r ∈ posts (pushToHomeDedupFilter.run q xs).1) : r.id ≠ p ∧ r.retweetOf ≠ p := by
  simp only [posts, pushToHomeDedupFilter, gate, partition, List.mem_filterMap,
    List.mem_filter] at hr
  obtain ⟨i, ⟨_, hk⟩, e⟩ := hr
  cases i <;> simp only [Item.post?, Option.some.injEq, reduceCtorEq] at e
  subst e
  simpa [notPushed, h] using hk

-- Both For You feed filters run before blending, ads first. The ad stage still
-- sees the organic copy that the next stage removes.
def pushedCopy : Item := .post {id := 5, author := 7}
def authorAd : Item := .ad {postId := 1, author := 7}
theorem feed_order_matters :
    let q : Query := {user := 9, pushToHome := some 5}
    survivors forYouPre q [pushedCopy, authorAd] = [] ∧
    survivors forYouPre.reverse q [pushedCopy, authorAd] = [authorAd] := by decide +kernel

/-! ## Conversation modules on Following -/

theorem focal_is_reply (rs : List FPost) (r : FPost) (hr : r ∈ rs) :
    ∃ s ∈ rs, s.root = r.root ∧ s.id = focalOf rs r.root := by
  unfold focalOf
  cases h : ((rs.filter (·.root == r.root)).map (·.id)).max? with
  | none =>
    rw [List.max?_eq_none_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    exact absurd (by simp) (h r hr)
  | some m =>
    obtain ⟨s, hs, e⟩ := List.mem_map.mp (List.max?_mem h)
    rw [List.mem_filter] at hs
    exact ⟨s, hs.1, by simpa using hs.2, e⟩

-- With distinct IDs, at most one reply per conversation root survives, and it
-- is the newest one by ID.
theorem one_reply_per_root (q : Query) (xs : List Item) (hn : ((posts xs).map (·.id)).Nodup)
    (r : FPost) (hr : .post r ∈ (invalidConversationModuleFilter.run q xs).1)
    (hi : r.isReply = true) : r.id = focalOf (replyPosts xs) r.root := by
  simp only [invalidConversationModuleFilter, partition, List.mem_filter] at hr
  have inposts {s : FPost} (h : s ∈ replyPosts xs) : s ∈ posts xs := (List.mem_filter.mp h).1
  have mem : r ∈ replyPosts xs :=
    List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hr.1, rfl⟩, hi⟩
  have focal : r.id ∈ focals (replyPosts xs) := by
    have h := hr.2
    simp only [inModule, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact h
    · refine Classical.byContradiction fun no => ?_
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at h
      refine h (List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by simpa using no⟩))
      exact List.mem_append_left _ (List.mem_map_of_mem mem)
  obtain ⟨t, ht, e⟩ := List.mem_map.mp focal
  obtain ⟨s, hs, root, id⟩ := focal_is_reply _ t ht
  have : s = r := nodup_map_inj hn (inposts hs) (inposts mem) (id.trans e)
  rw [← this, root, id]

theorem replies_unique_by_root (q : Query) (xs : List Item)
    (hn : ((posts xs).map (·.id)).Nodup) (r s : FPost)
    (hr : .post r ∈ (invalidConversationModuleFilter.run q xs).1)
    (hs : .post s ∈ (invalidConversationModuleFilter.run q xs).1)
    (ir : r.isReply = true) (is : s.isReply = true) (h : r.root = s.root) : r = s := by
  have e := (one_reply_per_root q xs hn r hr ir).trans
    (h ▸ (one_reply_per_root q xs hn s hs is).symm)
  simp only [invalidConversationModuleFilter, partition, List.mem_filter] at hr hs
  exact nodup_map_inj hn (List.mem_filterMap.mpr ⟨_, hr.1, rfl⟩)
    (List.mem_filterMap.mpr ⟨_, hs.1, rfl⟩) e

-- Ads, prompts and every other non-post item pass.
theorem module_keeps_others (q : Query) (xs : List Item) (i : Item) (hi : i ∈ xs)
    (h : i.post? = none) : i ∈ (invalidConversationModuleFilter.run q xs).1 := by
  refine List.mem_filter.mpr ⟨hi, ?_⟩
  cases i <;> simp [inModule, Item.post?] at h ⊢

/-! ## Ads never end up beside an already served post -/

def hot (q : Query) (a b : Item) : Bool :=
  (a.isAd && servedPost q b) || (b.isAd && servedPost q a)

def joint (q : Query) (l r : List Item) : Nat :=
  match l, r with
  | a :: _, b :: _ => (hot q a b).toNat
  | _, _ => 0

-- Number of adjacent pairs made of an ad and an already served post.
def heat (q : Query) : List Item → Nat
  | [] => 0
  | x :: xs => joint q [x] xs + heat q xs

theorem hot_comm (q : Query) (a b : Item) : hot q a b = hot q b a := Bool.or_comm ..

theorem joint_cons (q : Query) (x : Item) (l r : List Item) :
    joint q (x :: l) r = joint q [x] r := by cases r <;> rfl

theorem joint_flip (q : Query) (l r : List Item) : joint q l r = joint q r l := by
  cases l <;> cases r <;> simp [joint, hot_comm]

theorem heat_join (q : Query) (l r : List Item) :
    heat q (l.reverse ++ r) = heat q l + joint q l r + heat q r := by
  induction l generalizing r with
  | nil => cases r <;> simp [heat, joint]
  | cons x l ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih, joint_cons q x l r]
    simp only [heat]
    rw [joint_flip q l (x :: r), joint_cons q x r l]
    omega

theorem heat_append (q : Query) (l r : List Item) :
    heat q l ≤ heat q (l ++ r) ∧ heat q r ≤ heat q (l ++ r) := by
  have rev (l : List Item) : heat q l.reverse = heat q l := by
    have := heat_join q l []
    simpa [heat, joint, joint_flip q l []] using this
  have := heat_join q l.reverse r
  rw [List.reverse_reverse, rev] at this
  omega

theorem ad_not_served (q : Query) (x : Item) (h : x.isAd = true) : servedPost q x = false := by
  cases x <;> simp_all [Item.isAd, servedPost]

theorem hot_cold (q : Query) (a b : Item) (ha : a.isAd = false) (hb : b.isAd = false) :
    hot q a b = false := by simp [hot, ha, hb]

theorem find_served_some (q : Query) (xs up : List Item) (z : Zipper) (s : Side)
    (h : findServed q up xs = some (z, s)) :
    z.items = up.reverse ++ xs ∧ (s = .above → z.up.head?.any (servedPost q) = true) ∧
      (s = .below → z.down.head?.any (servedPost q) = true) := by
  induction xs generalizing up with
  | nil => simp [findServed] at h
  | cons x xs ih =>
    have step (h : findServed q (x :: up) xs = some (z, s)) := by
      have := ih _ h
      simpa using this
    unfold findServed at h
    cases x with
    | post p => exact step h
    | other n => exact step h
    | ad a =>
      simp only at h
      split at h
      · next c => cases h; exact ⟨rfl, fun _ => c, nofun⟩
      · split at h
        · next c => cases h; exact ⟨rfl, nofun, fun _ => c⟩
        · exact step h

theorem find_served_none (q : Query) (xs up : List Item) (h : findServed q up xs = none)
    (hu : ∀ u ∈ up.head?, u.isAd = true → xs.head?.any (servedPost q) = false) :
    joint q up xs + heat q xs = 0 := by
  induction xs generalizing up with
  | nil => cases up <;> rfl
  | cons x xs ih =>
    have fin (h : findServed q (x :: up) xs = none)
        (h1 : x.isAd = true → up.head?.any (servedPost q) = false ∧
          xs.head?.any (servedPost q) = false) : joint q up (x :: xs) + heat q (x :: xs) = 0 := by
      have r := ih _ h (by simpa using fun k => (h1 k).2)
      have : joint q up (x :: xs) = 0 := by
        cases up with
        | nil => rfl
        | cons u up =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
            Option.any_some] at hu h1
          simp only [joint, hot]
          cases a : u.isAd <;> cases b : x.isAd <;> simp_all
      rw [this, heat, ← joint_cons q x up xs]
      omega
    unfold findServed at h
    cases x with
    | post p => exact fin h (by simp [Item.isAd])
    | other n => exact fin h (by simp [Item.isAd])
    | ad a =>
      simp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · next c d => exact fin h fun _ => ⟨Bool.not_eq_true _ ▸ c, Bool.not_eq_true _ ▸ d⟩

-- Taking the chosen post out creates no new bad pair.
theorem pick_spec (q : Query) (ok : FPost → Bool) (xs : List Item) (prev : Item) (p : FPost)
    (ys : List Item) (h : pick ok prev xs = some (p, ys)) :
    heat q (prev :: ys) = heat q (prev :: xs) ∧ xs.Perm (.post p :: ys) ∧ ok p = true := by
  induction xs generalizing prev ys with
  | nil => simp [pick] at h
  | cons x xs ih =>
    have later (h : (pick ok x xs).map (fun r => (r.1, x :: r.2)) = some (p, ys)) :
        heat q (prev :: ys) = heat q (prev :: x :: xs) ∧
          (x :: xs).Perm (.post p :: ys) ∧ ok p = true := by
      obtain ⟨⟨p', ys'⟩, h', e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨h1, h2, h3⟩ := ih _ _ h'
      refine ⟨?_, (h2.cons x).trans (.swap ..), h3⟩
      rw [heat, h1, heat]; rfl
    unfold pick at h
    cases x with
    | ad a => exact later h
    | other n => exact later h
    | post r =>
      by_cases c : (!prev.isAd && !xs.head?.any Item.isAd && ok r) = true
      · simp only [c, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
        refine ⟨?_, .refl _, c.2⟩
        have a := hot_cold q prev (.post r) c.1.1 rfl
        cases xs with
        | nil => simp [heat, joint, a]
        | cons y ys =>
          have hy : y.isAd = false := by simpa using c.1.2
          simp [heat, joint, a, hot_cold q prev y c.1.1 hy, hot_cold q (.post r) y rfl hy]
      · simp only [c, Bool.false_eq_true, ite_false] at h
        exact later h

theorem pick_beyond_spec (q : Query) (ok : FPost → Bool) (xs : List Item) (p : FPost)
    (ys : List Item) (h : pickBeyond ok xs = some (p, ys)) :
    heat q ys = heat q xs ∧ xs.Perm (.post p :: ys) ∧ ok p = true ∧ ys.head? = xs.head? := by
  cases xs with
  | nil => simp [pickBeyond] at h
  | cons x xs =>
    obtain ⟨⟨p', ys'⟩, h', e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨h1, h2, h3⟩ := pick_spec q ok xs x _ _ h'
    exact ⟨h1, (h2.cons x).trans (.swap ..), h3, rfl⟩

theorem joint_head (q : Query) (l : List Item) {r s : List Item} (h : r.head? = s.head?) :
    joint q l r = joint q l s := by
  cases l <;> cases r <;> cases s <;> simp_all [joint]

theorem zipper_heat (q : Query) (z : Zipper) : heat q z.items =
    heat q z.up + joint q [.ad z.ad] z.up + joint q [.ad z.ad] z.down + heat q z.down := by
  rw [Zipper.items, heat_join, joint_flip, joint_cons, heat]; omega

theorem joint_served (q : Query) (a : Ad) (l : List Item) (h : l.head?.any (servedPost q) = true) :
    joint q [.ad a] l = 1 := by
  cases l with
  | nil => simp at h
  | cons x l => simp at h; simp [joint, hot, h, Item.isAd]

theorem joint_le (q : Query) (l r : List Item) : joint q l r ≤ 1 := by
  cases l <;> cases r <;> simp [joint, Bool.toNat_le]

theorem joint_fresh (q : Query) (a : Ad) (p : FPost) (l : List Item)
    (h : neighbourOk q a p = true) : joint q [.ad a] (.post p :: l) = 0 := by
  have : q.servedIds.contains p.id = false := by
    simp only [neighbourOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1
  simp only [joint, hot, servedPost, Item.isAd, this]; rfl

theorem joint_post_served (q : Query) (p : FPost) (l : List Item)
    (h : l.head?.any (servedPost q) = true) : joint q [.post p] l = 0 := by
  cases l with
  | nil => rfl
  | cons x l =>
    have : x.isAd = false := by
      cases x <;> simp_all [servedPost, Item.isAd]
    simp [joint, hot_cold q (.post p) x rfl this]

def adCount (xs : List Item) : Nat := xs.countP Item.isAd

-- Every loop iteration lowers the number of ads plus bad pairs. It keeps all
-- posts, and removes at most the one ad it reports.
theorem settle_step_spec (q : Query) (xs ys : List Item) (gone : Option Ad)
    (h : settleStep q xs = some (ys, gone)) :
    adCount ys + heat q ys < adCount xs + heat q xs ∧
    (ys ++ (gone.map Item.ad).toList).Perm xs := by
  obtain ⟨⟨z, side⟩, hf, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hz, hs⟩ := find_served_some q xs [] z side hf
  simp only [List.reverse_nil, List.nil_append] at hz
  subst hz
  -- The two ways a post can be moved next to the ad.
  have up_side (hs : z.up.head?.any (servedPost q) = true) (u d : List Item) (p : FPost)
      (hu : u.head? = z.up.head?) (hd : d.head? = z.down.head?)
      (e : heat q u + heat q d = heat q z.up + heat q z.down)
      (perm : (.post p :: u ++ d).Perm (z.up ++ z.down)) (ok : neighbourOk q z.ad p = true) :
      let w : Zipper := ⟨.post p :: u, z.ad, d⟩
      adCount w.items + heat q w.items < adCount z.items + heat q z.items ∧
        w.items.Perm z.items := by
    have pw : (Zipper.mk (.post p :: u) z.ad d).items.Perm z.items := by
      refine (List.perm_middle.trans ?_).trans List.perm_middle.symm
      refine List.Perm.cons _ ((List.reverse_perm _ |>.append_right _).trans (perm.trans ?_))
      exact (List.reverse_perm _).symm.append_right _
    refine ⟨?_, pw⟩
    have a : adCount (Zipper.mk (.post p :: u) z.ad d).items = adCount z.items := pw.countP_eq _
    have h1 := joint_served q z.ad z.up hs
    have h2 := joint_fresh q z.ad p u ok
    have h3 := joint_post_served q p u (hu ▸ hs)
    have h4 := joint_head q [.ad z.ad] hd
    have h5 := zipper_heat q z
    have h6 := zipper_heat q ⟨.post p :: u, z.ad, d⟩
    simp only [heat] at h6
    omega
  have down_side (hs : z.down.head?.any (servedPost q) = true) (u d : List Item) (p : FPost)
      (hu : u.head? = z.up.head?) (hd : d.head? = z.down.head?)
      (e : heat q u + heat q d = heat q z.up + heat q z.down)
      (perm : (.post p :: u ++ d).Perm (z.up ++ z.down)) (ok : neighbourOk q z.ad p = true) :
      let w : Zipper := ⟨u, z.ad, .post p :: d⟩
      adCount w.items + heat q w.items < adCount z.items + heat q z.items ∧
        w.items.Perm z.items := by
    have pw : (Zipper.mk u z.ad (.post p :: d)).items.Perm z.items := by
      refine (List.perm_middle.trans ?_).trans List.perm_middle.symm
      refine List.Perm.cons _ ((List.reverse_perm _ |>.append_right _).trans ?_)
      exact List.perm_middle.trans (perm.trans ((List.reverse_perm _).symm.append_right _))
    refine ⟨?_, pw⟩
    have a : adCount (Zipper.mk u z.ad (.post p :: d)).items = adCount z.items := pw.countP_eq _
    have h1 := joint_served q z.ad z.down hs
    have h2 := joint_fresh q z.ad p d ok
    have h3 := joint_post_served q p d (hd ▸ hs)
    have h4 := joint_head q [.ad z.ad] hu
    have h5 := zipper_heat q z
    have h6 := zipper_heat q ⟨u, z.ad, .post p :: d⟩
    simp only [heat] at h6
    omega
  have drop (hs : joint q [.ad z.ad] z.up + joint q [.ad z.ad] z.down ≥ 1) :
      adCount (z.up.reverse ++ z.down) + heat q (z.up.reverse ++ z.down) <
        adCount z.items + heat q z.items ∧
      ((z.up.reverse ++ z.down) ++ [Item.ad z.ad]).Perm z.items := by
    have p : ((z.up.reverse ++ z.down) ++ [Item.ad z.ad]).Perm z.items := by
      refine List.perm_append_comm.trans ?_
      show (Item.ad z.ad :: (z.up.reverse ++ z.down)).Perm (z.up.reverse ++ Item.ad z.ad :: z.down)
      exact List.perm_middle.symm
    refine ⟨?_, p⟩
    have a : adCount ((z.up.reverse ++ z.down) ++ [Item.ad z.ad]) = adCount z.items := p.countP_eq _
    simp only [adCount, List.countP_append, List.countP_cons, List.countP_nil, Item.isAd,
      ite_true] at a ⊢
    have := joint_le q z.up z.down
    rw [heat_join, zipper_heat]
    omega
  -- Where the moved post came from.
  have source {u d p} (h : (pickBeyond (neighbourOk q z.ad) z.up).map
        (fun r => (r.1, {z with up := r.2})) = some (p, Zipper.mk u z.ad d) ∨
      (pickBeyond (neighbourOk q z.ad) z.down).map
        (fun r => (r.1, {z with down := r.2})) = some (p, Zipper.mk u z.ad d)) :
      u.head? = z.up.head? ∧ d.head? = z.down.head? ∧
      heat q u + heat q d = heat q z.up + heat q z.down ∧
      (.post p :: u ++ d).Perm (z.up ++ z.down) ∧ neighbourOk q z.ad p = true := by
    rcases h with h | h <;> obtain ⟨⟨p', v⟩, h, e⟩ := Option.map_eq_some_iff.mp h <;>
      simp only [Prod.mk.injEq, Zipper.mk.injEq, true_and] at e <;>
      obtain ⟨h1, h2, h3, h4⟩ := pick_beyond_spec q _ _ _ _ h
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨h4, rfl, by omega, (h2.symm.append_right _), h3⟩
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, h4, by omega, (List.perm_middle.symm.trans (h2.symm.append_left _)), h3⟩
  have split_or {α} {a b : Option α} {c : α} (h : a.or b = some c) : a = some c ∨ b = some c := by
    cases a <;> simp_all
  have keeps {p : FPost} {w : Zipper} (h : (pickBeyond (neighbourOk q z.ad) z.up).map
        (fun r => (r.1, {z with up := r.2})) = some (p, w) ∨
      (pickBeyond (neighbourOk q z.ad) z.down).map
        (fun r => (r.1, {z with down := r.2})) = some (p, w)) : w.ad = z.ad := by
    rcases h with h | h <;> obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h <;> cases e <;> rfl
  cases side with
  | above =>
    replace hs := hs.1 rfl
    simp only at h
    split at h
    · next p w _ o =>
      have o := split_or o
      obtain ⟨u, a, d⟩ := w
      have : a = z.ad := keeps o
      subst this
      obtain ⟨h1, h2, h3, h4, h5⟩ := source o
      cases h
      simpa using up_side hs u d p h1 h2 h3 h4 h5
    · next e _ => cases e
    · cases h
      exact drop (by have := joint_served q z.ad z.up hs; omega)
  | below =>
    replace hs := hs.2 rfl
    simp only at h
    split at h
    · next e _ => cases e
    · next p w _ o =>
      have o := (split_or o).symm
      obtain ⟨u, a, d⟩ := w
      have : a = z.ad := keeps o
      subst this
      obtain ⟨h1, h2, h3, h4, h5⟩ := source o
      cases h
      simpa using down_side hs u d p h1 h2 h3 h4 h5
    · cases h
      exact drop (by have := joint_served q z.ad z.down hs; omega)

theorem heat_le (q : Query) (xs : List Item) : heat q xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => have := joint_le q [x] xs; simp only [heat, List.length_cons]; omega

-- The upstream `while let` always stops, within twice the feed length.
theorem settle_done (q : Query) (n : Nat) (xs : List Item)
    (h : adCount xs + heat q xs ≤ n) :
    settleStep q (settle q n xs).1 = none ∧
    ((settle q n xs).1 ++ (settle q n xs).2).Perm xs ∧
    ∀ i ∈ (settle q n xs).2, i.isAd = true := by
  induction n generalizing xs with
  | zero =>
    refine ⟨?_, by simp [settle], by simp [settle]⟩
    cases s : settleStep q xs with
    | none => exact s
    | some r => have := (settle_step_spec q xs r.1 r.2 s).1; omega
  | succ n ih =>
    unfold settle
    cases s : settleStep q xs with
    | none => exact ⟨s, by simp, by simp⟩
    | some r =>
      obtain ⟨ys, gone⟩ := r
      obtain ⟨h1, h2⟩ := settle_step_spec q xs ys gone s
      obtain ⟨i1, i2, i3⟩ := ih ys (by omega)
      cases gone with
      | none => exact ⟨i1, i2.trans (by simpa using h2), i3⟩
      | some a =>
        refine ⟨i1, ?_, ?_⟩
        · exact List.perm_middle.trans ((i2.cons _).trans
            (List.perm_append_comm (l₁ := [Item.ad a]).trans (by simpa using h2)))
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · rfl
          · exact i3 i hi

theorem settle_cold (q : Query) (xs : List Item) :
    heat q (settle q (2 * xs.length) xs).1 = 0 := by
  have h := (settle_done q (2 * xs.length) xs (by
    have := heat_le q xs
    have : adCount xs ≤ xs.length := List.countP_le_length
    omega)).1
  have := find_served_none q _ [] (Option.map_eq_none_iff.mp h) (by simp)
  omega

theorem trim_perm (xs : List Item) : ((trimAds xs).1 ++ (trimAds xs).2).Perm xs := by
  have a := List.takeWhile_append_dropWhile (p := Item.isAd) (l := xs.reverse)
  have b := List.takeWhile_append_dropWhile (p := Item.isAd)
    (l := (xs.reverse.dropWhile Item.isAd).reverse)
  simp only [trimAds]
  refine List.Perm.trans ?_ (List.reverse_perm xs)
  conv => rhs; rw [← a]
  refine List.perm_append_comm.trans ?_
  rw [List.append_assoc, b]
  exact List.Perm.append_left _ (List.reverse_perm _)

theorem trim_ads (xs : List Item) : ∀ i ∈ (trimAds xs).2, i.isAd = true := by
  intro i hi
  simp only [trimAds] at hi
  have all (l : List Item) : ∀ i ∈ l.takeWhile Item.isAd, i.isAd = true := by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.takeWhile_cons]; split <;> simp_all
  rcases List.mem_append.mp hi with hi | hi <;> exact all _ i hi

theorem trim_infix (xs : List Item) : ∃ l r, xs = l ++ ((trimAds xs).1 ++ r) := by
  have a := congrArg List.reverse
    (List.takeWhile_append_dropWhile (p := Item.isAd) (l := xs.reverse))
  have b := List.takeWhile_append_dropWhile (p := Item.isAd)
    (l := (xs.reverse.dropWhile Item.isAd).reverse)
  rw [List.reverse_append, List.reverse_reverse] at a
  refine ⟨(xs.reverse.dropWhile Item.isAd).reverse.takeWhile Item.isAd,
    (xs.reverse.takeWhile Item.isAd).reverse, ?_⟩
  simp only [trimAds]
  rw [← List.append_assoc, b, a]

theorem ad_adjacent_cold (q : Query) (h : q.servedIds.isEmpty = false) (xs : List Item) :
    heat q (adAdjacent q xs).1 = 0 := by
  have c := settle_cold q xs
  simp only [adAdjacent, h, Bool.false_eq_true, ite_false]
  split
  · exact c
  · obtain ⟨l, r, e⟩ := trim_infix (settle q (2 * xs.length) xs).1
    have h1 := (heat_append q l ((trimAds (settle q (2 * xs.length) xs).1).1 ++ r)).2
    have h2 := (heat_append q (trimAds (settle q (2 * xs.length) xs).1).1 r).1
    rw [← e] at h1
    show heat q (trimAds (settle q (2 * xs.length) xs).1).1 = 0
    omega

theorem cold_pairs (q : Query) (l r : List Item) (a b : Item)
    (h : heat q (l ++ a :: b :: r) = 0) : hot q a b = false := by
  have := (heat_append q l (a :: b :: r)).2
  simp only [heat, joint] at this
  cases k : hot q a b with
  | false => rfl
  | true => simp [k] at this; omega

-- With the filter on: no ad touches an already served post, no post or prompt
-- is lost, and everything removed is an ad.
theorem ad_adjacent_contract (q : Query) (xs : List Item) :
    (∀ l r a b, (adAdjacent q xs).1 = l ++ a :: b :: r →
      ¬(a.isAd ∧ servedPost q b) ∧ ¬(b.isAd ∧ servedPost q a)) ∧
    ((adAdjacent q xs).1 ++ (adAdjacent q xs).2).Perm xs ∧
    ∀ i ∈ (adAdjacent q xs).2, i.isAd = true := by
  refine ⟨fun l r a b e => ?_, ?_, ?_⟩
  · have : hot q a b = false := by
      cases h : q.servedIds.isEmpty with
      | false => exact cold_pairs q l r a b (e ▸ ad_adjacent_cold q h xs)
      | true =>
        have none (i : Item) : servedPost q i = false := by
          cases i <;> simp_all [servedPost]
        simp [hot, none]
    simpa [hot] using this
  · have d := settle_done q (2 * xs.length) xs (by
      have := heat_le q xs
      have : adCount xs ≤ xs.length := List.countP_le_length
      omega)
    simp only [adAdjacent]
    split
    · simp
    · split
      · exact d.2.1
      · refine List.Perm.trans ?_ d.2.1
        refine (List.perm_append_comm_assoc ..).trans ?_
        exact (List.perm_append_comm).trans ((trim_perm _).append_right _)
  · have d := settle_done q (2 * xs.length) xs (by
      have := heat_le q xs
      have : adCount xs ≤ xs.length := List.countP_le_length
      omega)
    intro i hi
    simp only [adAdjacent] at hi
    split at hi
    · simp at hi
    · split at hi
      · exact d.2.2 i hi
      · rcases List.mem_append.mp hi with hi | hi
        · exact d.2.2 i hi
        · exact trim_ads _ i hi

/-! ## Published feeds, end to end -/

theorem feed_conserves : ∀ f ∈ forYouPre ++ forYouPost ++ rankedFollowingPre ++ followingPre,
    Conserves id f := by
  simp only [forYouPre, forYouPost, rankedFollowingPre, followingPre, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact fun _ xs => (partition_perm _ xs).map id
  · exact gate_conserves _ _ _ _
  · exact fun q xs => (ad_adjacent_contract q xs).2.1.map id
  · exact fun _ xs => (partition_perm _ xs).map id
  · exact fun _ xs => (partition_perm _ xs).map id
  · exact fun _ xs => (partition_perm _ xs).map id

-- `mid` is the blender. It may drop and reorder items, and `added` covers what
-- it inserts, such as the pinned notification post.
theorem for_you_feed (q : Query) (xs : List Item) (size : Nat) (mid : List Item → List Item)
    (added : Item → Prop) (hm : ∀ ys, ∀ y ∈ mid ys, y ∈ ys ∨ added y)
    (hs : organicSameAuthorAdFilter.enable q = true) :
    let out := execute forYouPre forYouPost size mid q xs
    out.length ≤ size ∧
    (∀ a, .ad a ∈ out → added (.ad a) ∨
      (.ad a ∈ xs ∧ (0 ≤ a.author → a.author.toUInt64 ∉ organicAuthors xs))) ∧
    (∀ p, q.pushToHome = some p → ∀ r, .post r ∈ out →
      added (.post r) ∨ (r.id ≠ p ∧ r.retweetOf ≠ p)) ∧
    (adAdjacentServedFilter.enable q = true → ∀ l r a b, out = l ++ a :: b :: r →
      ¬(a.isAd ∧ servedPost q b) ∧ ¬(b.isAd ∧ servedPost q a)) := by
  have cons : ∀ f ∈ forYouPost, Conserves id f :=
    fun f hf => feed_conserves f (by simp [hf])
  have pre {y} (h : y ∈ survivors forYouPre q xs) :
      y ∈ (organicSameAuthorAdFilter.run q xs).1 ∧
      (q.pushToHome.isSome = true → notPushed q y = true) := by
    simp only [forYouPre, survivors_cons, survivors_nil, hs, ite_true] at h
    split at h
    · exact ⟨(List.mem_filter.mp h).1, fun _ => (List.mem_filter.mp h).2⟩
    · next c => exact ⟨h, fun k => absurd k c⟩
  refine ⟨by simp [execute]; omega, fun a ha => ?_, fun p hp r hr => ?_, fun on l r a b e => ?_⟩
  · rcases hm _ _ (execute_mem cons ha).2 with h | h
    · have := (same_author_ads q xs _).mp (pre h).1
      exact .inr ⟨this.1, this.2 a rfl⟩
    · exact .inl h
  · rcases hm _ _ (execute_mem cons hr).2 with h | h
    · have := (pre h).2 (by simp [hp])
      exact .inr (by simpa [notPushed, hp] using this)
    · exact .inl h
  · -- A prefix of a clean list is clean.
    have full : survivors forYouPost q (mid (survivors forYouPre q xs)) =
        (adAdjacent q (mid (survivors forYouPre q xs))).1 := by
      simp only [forYouPost, survivors_cons, survivors_nil, on]; rfl
    refine (ad_adjacent_contract q (mid (survivors forYouPre q xs))).1 l
      (r ++ (adAdjacent q (mid (survivors forYouPre q xs))).1.drop size) a b ?_
    have := (List.take_append_drop size (adAdjacent q (mid (survivors forYouPre q xs))).1).symm
    rw [← full] at this ⊢
    rw [execute] at e
    rw [e] at this
    simpa using this

-- Following: same-author ads go, then conversations collapse to one reply each.
theorem following_feed (q : Query) (xs : List Item) (size : Nat) (mid : List Item → List Item)
    (added : Item → Prop) (hm : ∀ ys, ∀ y ∈ mid ys, y ∈ ys ∨ added y)
    (hs : organicSameAuthorAdFilter.enable q = true) (hn : ((posts xs).map (·.id)).Nodup) :
    let out := execute followingPre followingPost size mid q xs
    out.length ≤ size ∧
    (∀ a, .ad a ∈ out → added (.ad a) ∨
      (.ad a ∈ xs ∧ (0 ≤ a.author → a.author.toUInt64 ∉ organicAuthors xs))) ∧
    (∀ r s, .post r ∈ out → .post s ∈ out → r.isReply = true → s.isReply = true →
      r.root = s.root → r = s ∨ added (.post r) ∨ added (.post s)) := by
  have mem {y} (h : y ∈ execute followingPre followingPost size mid q xs) :
      y ∈ (invalidConversationModuleFilter.run q (organicSameAuthorAdFilter.run q xs).1).1 ∨
        added y := by
    have h := List.mem_of_mem_take h
    simp only [followingPost, survivors_nil] at h
    have h := hm _ _ h
    rwa [followingPre, survivors_cons, survivors_cons, survivors_nil, hs] at h
  have uniq : ((posts (organicSameAuthorAdFilter.run q xs).1).map (·.id)).Nodup :=
    List.Nodup.sublist (((List.filter_sublist).filterMap _).map _) hn
  refine ⟨by simp [execute]; omega, fun a ha => ?_, fun r s hr hs ir is e => ?_⟩
  · rcases mem ha with h | h
    · have := (same_author_ads q xs _).mp (List.mem_filter.mp h).1
      exact .inr ⟨this.1, this.2 a rfl⟩
    · exact .inl h
  · rcases mem hr with h1 | h1
    · rcases mem hs with h2 | h2
      · exact .inl (replies_unique_by_root q _ uniq r s h1 h2 ir is e)
      · exact .inr (.inr h2)
    · exact .inr (.inl h1)

-- Ranked Following runs only the same-author ad filter on its feed.
theorem ranked_following_feed (q : Query) (xs : List Item) (size : Nat)
    (mid : List Item → List Item) (added : Item → Prop)
    (hm : ∀ ys, ∀ y ∈ mid ys, y ∈ ys ∨ added y)
    (hs : organicSameAuthorAdFilter.enable q = true) :
    let out := execute rankedFollowingPre rankedFollowingPost size mid q xs
    out.length ≤ size ∧ ∀ a, .ad a ∈ out → added (.ad a) ∨
      (.ad a ∈ xs ∧ (0 ≤ a.author → a.author.toUInt64 ∉ organicAuthors xs)) := by
  refine ⟨by simp [execute]; omega, fun a ha => ?_⟩
  have h := List.mem_of_mem_take ha
  simp only [rankedFollowingPost, survivors_nil] at h
  rcases hm _ _ h with h | h
  · rw [rankedFollowingPre, survivors_cons, survivors_nil, hs] at h
    have := (same_author_ads q xs _).mp h
    exact .inr ⟨this.1, this.2 a rfl⟩
  · exact .inl h

end XFilters
