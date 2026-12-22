import ColdProof.Source

/-!
What `author_cold_start.rs` computes, written out, and how its inputs are encoded.

Nothing here is assumed about the Rust text. `ColdProof/Leaves.lean` and `ColdProof/Whole.lean` prove
that running the parsed text gives these definitions.
-/
namespace ColdProof
open Bridge (Val FloatModel)
variable {F : Type}

/-! ## Data -/

inductive Arm | holdout | control | treatment
  deriving DecidableEq, Repr
inductive Corpus | notBucketed | control | treatment
  deriving DecidableEq, Repr

/-- The candidate fields that the file reads. `rest` is every other field. -/
structure Post (F : Type) where
  tweet_id : Nat
  author_id : Nat
  in_reply_to_tweet_id : Option Nat := none
  retweeted_tweet_id : Option Nat := none
  author_followers_count : Option Int := none
  view_count_on_home : Option Nat := none
  fav_count : Option Int := none
  language_code : Option String := none
  rest : List (String × Val F) := []

/-- The values of the feature switches that the file reads, in the units it declares. -/
structure Switches (F : Type) where
  enabled : Bool
  tracked : String
  followerCap : Int
  impressions : Nat
  maxAgeSecs : Nat
  ratio : F
  slotMin : Nat
  slotMax : Nat
  thompson : Bool
  alpha0 : F
  beta0 : F
  scale : F
  topK : Nat
  viewerTreatment : Bool
  viewerControl : Bool

/-- The query fields that the file reads. -/
structure Query (F : Type) where
  topic_ids : List Int := []
  understood_languages : Option (List String) := none
  params : List (String × Val F)
  rest : List (String × Val F) := []

/-! ## Encoding -/

def u64 (n : Nat) : Val F := .int .u64 (n : Int)
def usz (n : Nat) : Val F := .int .usize (n : Int)
def optV {α} (e : α → Val F) : Option α → Val F
  | none => .none
  | some x => .some (e x)
def strs (xs : List String) : Val F := .list (xs.map .str)
def flts (xs : List F) : Val F := .list (xs.map .flt)

def Arm.enc : Arm → Val F
  | .holdout => .ctor "ViewerArm::Holdout" []
  | .control => .ctor "ViewerArm::Control" []
  | .treatment => .ctor "ViewerArm::Treatment" []
def Corpus.enc : Corpus → Val F
  | .notBucketed => .ctor "AuthorCorpus::NotBucketed" []
  | .control => .ctor "AuthorCorpus::Control" []
  | .treatment => .ctor "AuthorCorpus::Treatment" []

def Post.enc (c : Post F) : Val F := .struct "PostCandidate" ([
  ("tweet_id", u64 c.tweet_id), ("author_id", u64 c.author_id),
  ("in_reply_to_tweet_id", optV u64 c.in_reply_to_tweet_id),
  ("retweeted_tweet_id", optV u64 c.retweeted_tweet_id),
  ("author_followers_count", optV (.int .i32) c.author_followers_count),
  ("view_count_on_home", optV u64 c.view_count_on_home),
  ("fav_count", optV (.int .i64) c.fav_count),
  ("language_code", optV .str c.language_code)] ++ c.rest)

def Query.enc (q : Query F) : Val F := .struct "ScoredPostsQuery" ([
  ("topic_ids", .list (q.topic_ids.map (.int .i64))),
  ("understood_languages", optV strs q.understood_languages),
  ("params", .struct "Params" q.params)] ++ q.rest)

/-- The table holds these values under the names of the features, with the types they declare. -/
structure Table (tbl : List (String × Val F)) (p : Switches F) : Prop where
  enabled : Bridge.assoc "EnableViewerColdStart" tbl = some (.bool p.enabled)
  tracked : Bridge.assoc "ColdStartTrackedIds" tbl = some (.str p.tracked)
  followerCap : Bridge.assoc "ColdStartFollowerCap" tbl = some (.int .i64 p.followerCap)
  impressions : Bridge.assoc "ColdStartImpressionThreshold" tbl = some (.int .u32 p.impressions)
  maxAge : Bridge.assoc "ColdStartMaxPostAgeSecs" tbl = some (.int .u64 p.maxAgeSecs)
  ratio : Bridge.assoc "LowImpressionsMaxPositionRatio" tbl = some (.flt p.ratio)
  slotMin : Bridge.assoc "ColdStartSlotMin" tbl = some (.int .u32 p.slotMin)
  slotMax : Bridge.assoc "ColdStartSlotMax" tbl = some (.int .u32 p.slotMax)
  thompson : Bridge.assoc "EnableColdStartThompsonSampling" tbl = some (.bool p.thompson)
  alpha0 : Bridge.assoc "ColdStartBetaAlpha0" tbl = some (.flt p.alpha0)
  beta0 : Bridge.assoc "ColdStartBetaBeta0" tbl = some (.flt p.beta0)
  scale : Bridge.assoc "ColdStartImpressionScale" tbl = some (.flt p.scale)
  topK : Bridge.assoc "ColdStartTsTopK" tbl = some (.int .u32 p.topK)
  viewerTreatment : Bridge.assoc "PhoenixMoeCodivertViewerIsTreatment" tbl = some (.bool p.viewerTreatment)
  viewerControl : Bridge.assoc "PhoenixMoeCodivertViewerIsControl" tbl = some (.bool p.viewerControl)
  /-- `u32` ranges, so that the casts change nothing. -/
  small : p.impressions < 2 ^ 32 ∧ p.slotMin < 2 ^ 32 ∧ p.slotMax < 2 ^ 32 ∧ p.topK < 2 ^ 32

/-! ## The published language tables -/

def textless : List String := ["art", "art-x-emoji", "qam", "qct", "qht", "qme", "qst", "und", "zxx"]
def aliases : List (String × String) :=
  [("ar-x-fm", "ar"), ("en-gb", "en"), ("en-ss", "en"), ("en-xx", "en"), ("eo", "en"), ("fil", "tl"),
   ("ga", "en"), ("gl", "sp"), ("he", "iw"), ("hr", "en"), ("id", "in"), ("msa", "ms"), ("sq", "en"),
   ("xx-lc", "en"), ("zh-cn", "zh"), ("zh-tw", "zh")]

/-! ## Parameters -/

def arm (p : Switches F) : Arm :=
  if p.viewerTreatment then .treatment else if p.viewerControl then .control else .holdout

/-- The viewer's languages, unless there are none or all of them are codes for posts without text. -/
def viewerLanguages (o : Option (List String)) : Option (List String) :=
  o.filter fun ls => ls.any fun l => !textless.contains l

/-- `ColdStartParams`. -/
def knobs (p : Switches F) (langs : Option (List String)) : Val F := .struct "ColdStartParams" [
  ("enabled", .bool p.enabled), ("tracked_ids", .str p.tracked), ("arm", (arm p).enc),
  ("follower_cap", .int .i64 p.followerCap), ("impression_threshold", u64 p.impressions),
  ("max_post_age", .int .u128 ((p.maxAgeSecs * 1000000000 : Nat) : Int)), ("max_position_ratio", .flt p.ratio),
  ("slot_min", usz p.slotMin), ("slot_max", usz p.slotMax), ("use_thompson_sampling", .bool p.thompson),
  ("beta_alpha0", .flt p.alpha0), ("beta_beta0", .flt p.beta0), ("impression_scale", .flt p.scale),
  ("ts_top_k", usz p.topK), ("viewer_languages", optV strs (viewerLanguages langs))]

/-! ## The rule -/

section
variable (W : World F)

def zero : F := W.fm.lit 0 1
/-- `scores[i]`. -/
def nth (xs : List F) (i : Nat) : F := xs[i]?.getD (zero W)

/-- Higher score first, then the earlier post. -/
def before (xs : List F) (i j : Nat) : Ordering :=
  (W.fm.total (nth W xs j) (nth W xs i)).then (compare i j)
/-- The posts whose score is not `0.0`, best first. -/
def order (xs : List F) : List Nat :=
  ((List.range xs.length).filter fun i => !W.fm.eq (nth W xs i) (zero W)).mergeSort fun i j => before W xs i j != .gt
/-- The place of post `i` in that order, from zero. A post with score `0.0` has none. -/
def place (xs : List F) (i : Nat) : Option Nat := (order W xs).idxOf? i
/-- Posts at this place or later cannot be picked. -/
def cutoff (p : Switches F) (xs : List F) : Nat := W.toUsize (W.fm.mul p.ratio (W.fm.ofInt (order W xs).length))

/-- All scores, highest first. -/
def ranked (xs : List F) : List F := xs.mergeSort fun a b => W.fm.total b a != .gt

/-- The author's group, as the rules give it. -/
def corpusOf (a : Nat) : Corpus :=
  if W.rules "AuthorIsTreatment" a then .treatment else if W.rules "AuthorIsControl" a then .control else .notBucketed

/-- What a post in language `l` is compared with. -/
def normal (l : String) : String := ((aliases.find? fun a => a.1 == M.lower l).map (·.2)).getD l

def original (c : Post F) : Bool := c.in_reply_to_tweet_id.isNone && c.retweeted_tweet_id.isNone
def smallAuthor (p : Switches F) (c : Post F) : Bool := c.author_followers_count.any (· ≤ p.followerCap)
def rightArm (p : Switches F) (c : Post F) : Bool :=
  match arm p with
  | .holdout => true
  | .control => corpusOf W c.author_id == .control
  | .treatment => corpusOf W c.author_id == .treatment
def fresh (p : Switches F) (age : Option Nat) : Bool := age.any (· ≤ p.maxAgeSecs * 1000000000)
def placed (p : Switches F) (xs : List F) (i : Nat) : Bool := (place W xs i).any (· < cutoff W p xs)
def unseen (p : Switches F) (c : Post F) : Bool := c.view_count_on_home.any (· < p.impressions)
def readable (langs : Option (List String)) (c : Post F) : Bool :=
  (viewerLanguages langs).all fun ls => c.language_code.all fun l => ls.contains (normal l)

/-- Every gate, for the post at index `i` whose age was read as `age`. -/
def gates (p : Switches F) (langs : Option (List String)) (xs : List F) (c : Post F) (i : Nat) (age : Option Nat) : Bool :=
  original c && smallAuthor p c && rightArm W p c && fresh p age && placed W p xs i && unseen p c && readable langs c

/-- The indices of the posts that pass. `ages i` is the reading for post `i`. -/
def eligible (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F)
    (ages : Nat → Option Nat) : List Nat :=
  (cs.zipIdx.filter fun x => gates W p langs xs x.1 x.2 (ages x.2)).map (·.2)

/-- `i` against `j` by score, then by index. -/
def byScore (xs : List F) (i j : Nat) : Ordering := (W.fm.total (nth W xs i) (nth W xs j)).then (compare i j)
/-- The highest score. Among equal scores the later post. -/
def best (xs : List F) : List Nat → Option Nat
  | [] => none
  | i :: is => some (is.foldl (fun a b => if byScore W xs a b = .gt then a else b) i)

/-- The parameters of the Beta distribution for a post. -/
def posterior (p : Switches F) (c : Post F) : F × F :=
  let n := W.fm.mul p.scale (W.fm.ofInt (c.view_count_on_home.getD 0 : Nat))
  let x := W.fm.min (W.fm.ofInt (max (c.fav_count.getD 0) 0)) n
  (W.fm.add p.alpha0 x, W.fm.add p.beta0 (W.fm.max (W.fm.sub n x) (zero W)))

/-- Highest draw first, then the earlier post. -/
def byDraw (draw : Nat → F) (i j : Nat) : Ordering := (W.fm.total (draw j) (draw i)).then (compare i j)
/-- With sampling off, with `top_k` zero or with a prior that is not positive, the best score.
Otherwise the best score among the `top_k` highest draws. -/
def pick (p : Switches F) (xs : List F) (draw : Nat → F) (e : List Nat) : Option Nat :=
  if p.thompson && !(p.topK == 0 || W.fm.le p.alpha0 (zero W) || W.fm.le p.beta0 (zero W)) then
    best W xs ((e.mergeSort fun i j => byDraw W draw i j != .gt).take p.topK)
  else best W xs e

/-- The range of target places in a pool of `n`: `lo ≤ rank < hi`. -/
def slotHi (p : Switches F) (n : Nat) : Nat := min p.slotMax n
def slotLo (p : Switches F) (n : Nat) : Nat := min p.slotMin (slotHi p n)

/-- What the scorer returns: the scores, and which post was lifted to which place. -/
structure Outcome (F : Type) where
  scores : List F
  lift : Option (Nat × Nat)

def Outcome.enc (o : Outcome F) : Val F := .struct "ColdStartOutcome" [("scores", flts o.scores),
  ("lift", optV (fun l => .struct "ColdStartLift" [("index", usz l.1), ("rank", usz l.2)]) o.lift)]

/-- The lift, for a target place `rank` and given readings and draws. -/
def lifted (p : Switches F) (langs : Option (List String)) (cs : List (Post F)) (xs : List F) (rank : Nat)
    (ages : Nat → Option Nat) (draw : Nat → F) : Outcome F :=
  match pick W p xs draw (eligible W p langs cs xs ages) with
  | none => ⟨xs, none⟩
  | some i => ⟨xs.set i (W.fm.max (nth W xs i) (nth W (ranked W xs) rank)), some (i, rank)⟩
end

/-! ## Linking -/

section
variable (W : World F)

def usizeMax : List (String × Val F) := [("usize::MAX", usz (2 ^ 64 - 1))]

def link (fns : List (String × Fn F)) (self : String := "Self") : Ctx F :=
  { world := W, consts := ("TEXTLESS_LANGUAGES", constV W Src.textless) ::
      ("TWEET_LANGUAGE_ALIASES", constV W Src.aliases) :: usizeMax, fns, self }

/-- `Duration::from_secs`, in nanoseconds. -/
def fromSecs : Fn F
  | [.int .u64 n], t => .ok (.int .u128 (n * 1000000000)) t
  | _, _ => .stuck "from_secs"
/-- `duration_since_creation_opt` reads the clock. -/
def ageFn : Fn F
  | [.int .u64 id], t => .ok (optV (fun n => .int .u128 (n : Nat)) (W.age t id.toNat)) (t + 1)
  | _, _ => .stuck "duration_since_creation_opt"
/-- `rand::rng()`: the handle of the thread's generator. -/
def rngFn : Fn F
  | [], t => .ok rngV t
  | _, _ => .stuck "rng"
/-- `Beta::new`. -/
def betaNew : Fn F
  | [.flt a, .flt b], t => .ok (if W.betaOk a b then .ctor "Ok" [.ctor "Beta" [.flt a, .flt b]] else .ctor "Err" [.str "beta"]) t
  | _, _ => .stuck "Beta::new"
/-- `HashMap::new`. -/
def mapNew : Fn F
  | [], t => .ok (.map []) t
  | _, _ => .stuck "HashMap::new"
/-- A metric. It returns nothing and changes nothing. -/
def metric (n : Nat) : Fn F := fun vs t => if vs.length = n then .ok (.tup []) t else .stuck "metric"

def viewerArmFn : Fn F := callFn (link W []) Src.viewerArm
def viewerLanguagesFn : Fn F := callFn (link W []) Src.viewerLanguages
def readFn : Fn F := callFn (link W [("viewer_arm", viewerArmFn W), ("viewer_languages", viewerLanguagesFn W),
  ("Duration::from_secs", fromSecs)] "ColdStartParams") Src.read
def readableFn : Fn F := callFn (link W []) Src.readable
def positionsFn : Fn F := callFn (link W []) Src.positions
def baseFn : Fn F := callFn (link W []) Src.baseEligible
def corpusFn : Fn F := callFn (link W [("HashMap::new", mapNew)]) Src.authorCorpus
def targetFn : Fn F := callFn (link W [("rand::rng", rngFn)]) Src.target
def corpusEligibleFn : Fn F := callFn (link W []) Src.corpusEligible
def pickFn : Fn F := callFn (link W []) Src.pickByScore
def rewardFn : Fn F := callFn (link W [("Beta::new", betaNew W)]) Src.sampleReward
def thompsonFn : Fn F := callFn (link W [("pick_by_score", pickFn W), ("sample_reward", rewardFn W)]) Src.pickThompson
def applyFn : Fn F := callFn (link W [("positions_among_nonzero", positionsFn W),
  ("cold_start_base_eligible", baseFn W), ("cold_start_corpus_eligible", corpusEligibleFn W),
  ("duration_since_creation_opt", ageFn W), ("readable_by_viewer", readableFn W),
  ("pick_thompson", thompsonFn W), ("pick_by_score", pickFn W), ("rand::rng", rngFn),
  ("record_cold_started_posts", metric 2)]) Src.applyColdStart
def unchangedFn : Fn F := callFn (link W [] "ColdStartOutcome") Src.unchanged
def liftToRankFn : Fn F := callFn (link W []) Src.liftToRank
def decideFn : Fn F := callFn (link W [("ColdStartParams::read", readFn W), ("record_tracked_ids", metric 2),
  ("author_corpus", corpusFn W), ("ColdStartOutcome::unchanged", unchangedFn W),
  ("cold_start_target", targetFn W), ("apply_cold_start", applyFn W)]) Src.decide
def topicFn : Fn F := callFn (link W []) Src.isTopicRequest

/-- **The parsed `AuthorColdStart::apply_with_decisions`**, calling the parsed functions above. Outside it
are only the inputs in `World`, the metrics and the standard library. -/
def coldStartFn : Fn F := callFn { link W [("ColdStartOutcome::unchanged", unchangedFn W),
  ("record_cold_start_slot", metric 2)] with meths := [("is_topic_request", topicFn W), ("decide", decideFn W)] }
  Src.applyWithDecisions

/-- `AuthorColdStart`. Its only field is the evaluator of author rules. -/
def scorer : Val F := .struct "AuthorColdStart" [("author_rules", .ctor "AuthorRules" [])]
end
end ColdProof
