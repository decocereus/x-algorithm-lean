import AttachProof.Texts
import OutcomeProof.Examples

/-!
Requests on which the kernel runs the parsed scorer stage, with 64-bit floats. The answers of the services are made up. They show that each
case of the theorems occurs, and which values pass. They do not say what the real Phoenix answers.
-/
namespace AttachProof.Examples
open Bridge (Val assoc)
open OutcomeProof (Reply Past Row Out client fieldOf u64 usz)

abbrev V := Val Float

/-- A request: its posts, the switches, and what Phoenix answers. -/
structure Case where
  posts : List (Post Float)
  /-- `has_cached_posts`. Without `rescore` this is `reuses_cached_scores`. -/
  reuses : Bool := false
  /-- `rescore_cached_posts` -/
  rescore : Bool := false
  /-- The decider switch `disable_home_mixer_phoenix_ranker`. -/
  killed : Bool := false
  /-- The request has a `scoring_sequence`. -/
  sequence : Bool := true
  /-- That sequence has no actions in it. -/
  empty : Bool := false
  vmRank : Bool := false
  /-- Everything that `ImmersiveVideoScorer::enable` asks for. -/
  carousel : Bool := false
  tag : Int := 0
  /-- The request that was built has a candidate set. -/
  sets : Bool := true
  phoenix : Reply (Except V V) := .gave (.ok (.str "home"))
  immersive : Reply (Except V V) := .gave (.ok (.str "immersive"))
  /-- `video_open_score` by id, in the answer to each of the two calls. An id that is not listed gets a default. -/
  home : List (Nat × Float) := []
  video : List (Nat × Float) := []
  picks : List (Pick Float) := []
  vm : Option (VmResult Float) := none
  /-- What the bytes of a ranking mean. -/
  decoded : Option (List (Row Float)) := none
  /-- `VMRanker` runs after the two. DNS answers with these rows. -/
  ranking : Bool := false
  dns : List (Row Float) := []

def answerOf (home : List (Nat × Float)) (picks : List (Pick Float)) (vm : Option (VmResult Float)) : Answer Float where
  picks := picks
  vm := vm
  scores i := { videoOpen := (home.find? (·.1 = i)).map (·.2) }
  prob _ _ := none
  value _ _ := none
  backbone _ := none
  slate _ := none

def Case.outer (c : Case) : OutcomeProof.Examples.Case := { posts := [], dns := .gave (.ok c.dns), critic := c.vmRank }

/-- `serve_time_ms` is not looked at, the clock says 1000, and `VMRanker`'s value model gives every post 7. -/
def Case.services (c : Case) : Services Float where
  core := { c.outer.outside with decode := fun _ => c.decoded }
  empty := { tweet_id := 0, author_id := 0 }
  emptyScores := {}
  emptyQuality := .tup []
  decided _ s := c.killed && s = "disable_home_mixer_phoenix_ranker"
  read
    | .str "home" => answerOf c.home c.picks c.vm
    | _ => answerOf c.video [] none
  column _ := 0
  slateOf v := v
  helper g _ := .str g
  clock _ := .gave (some 1000)
  counts _ _ := .gave false
  build _ _ := .gave { sets := if c.sets then [.list []] else [] }
  engagers _ _ := .gave ()
  buildImmersive _ _ := .gave (.str "videos")
  predict vs _ := match vs with | [_, _, _, .str "videos"] => c.immersive | _ => c.phoenix

def Case.query (c : Case) : Query Float where
  req := { c.outer.query with
    hasCached := c.reuses
    rescore := c.rescore
    base := { params := [("PhoenixRankerFollowedUsersSize", usz 0), ("EnablePageDecodeRerank", .bool false), ("EnableHomeExcursionScores", .bool true),
      ("VMRankerContinuousIndices", .list []), ("RerankerHeadTag", .int .i64 c.tag), ("VideoCarouselImmersiveClusterId", .str "Experiment3Fou"),
      ("EnableVideoCarousel", .bool c.carousel), ("VideoCarouselImmersiveVqvWeight", .flt 1), ("VideoCarouselOpenTimesImmersiveDwellWeight", .flt 0),
      ("EnableRanking", .bool true)] ++ c.outer.query.base.params } }
  sequence := if c.sequence then some (if c.empty then .struct "Sequence" [("actions", .list [])] else .str "actions") else none
  immersive := some (.str "videos seen")
  decider := some (.str "decider")
  prediction := 77
  eligible := true

/-! ## What is shown -/

/-- A post after the stage: the id, `video_open_score`, `prediction_request_id`, the slot, whether a ranking is attached, the
`video_open_score` in `immersive_scores` (`none` without one), and `score`. -/
structure Seen where
  id : Nat
  opens : Option UInt64 := none
  request : Option Nat := none
  slot : Option Nat := none
  attached : Bool := false
  immersive : Option (Option UInt64) := none
  score : Option UInt64 := none
  deriving DecidableEq

def bits (x : Float) : Option UInt64 := some x.toBits
def float : Option V → Option UInt64
  | some (.some (.flt x)) => some x.toBits
  | _ => none
def nat : Option V → Option Nat
  | some (.some (.int _ n)) => some n.toNat
  | _ => none
def look (v : V) : Seen where
  id := match fieldOf "tweet_id" v with | some (.int _ n) => n.toNat | _ => 0
  opens := float ((fieldOf "phoenix_scores" v).bind (fieldOf "video_open_score"))
  request := nat (fieldOf "prediction_request_id" v)
  slot := nat (fieldOf "page_decode_slot" v)
  attached := match fieldOf "ranker_vm_rank" v with | some (.some _) => true | _ => false
  immersive := match fieldOf "immersive_scores" v with | some (.some s) => some (float (fieldOf "video_open_score" s)) | _ => none
  score := float (fieldOf "score" v)

inductive End | returned | panicked | silent | stuck
  deriving DecidableEq

/-- How the stage ended, the posts, and who was asked: Phoenix for the feed, Phoenix for these videos, or the ranker. -/
inductive Ask | home | videos (ids : List Nat) | ranker
  deriving DecidableEq
structure Shown where
  how : End
  posts : List Seen
  asked : List Ask
  deriving DecidableEq

def asks (h : Past Float) : List Ask := h.calls.filterMap fun e => match e.name, e.args with
  | "predict", [_, _, _, .struct _ _] => some .home
  | "build_immersive_prediction_request", [_, .list vs] => some (.videos (vs.map fun v => (look v).id))
  | "rank", _ => some .ranker
  | _, _ => none

def summary : Out Float V → Shown
  | .ok (.list vs) h => ⟨.returned, vs.map look, asks h⟩
  | .ok _ _ | .stuck _ => ⟨.stuck, [], []⟩
  | .panic h => ⟨.panicked, [], asks h⟩
  | .never h => ⟨.silent, [], asks h⟩

/-- The stage with the texts `t`. -/
def Case.with (c : Case) (t : Texts) : Shown :=
  let A := c.services
  summary (if c.ranking then stagedFn A t [("VMRanker", ranker A)] [pipelineV [OutcomeProof.Built.enc ⟨false, false⟩], c.query.enc, .list (c.posts.map Post.enc)] {}
    else stagedFn A t [] [pipelineV [], c.query.enc, .list (c.posts.map Post.enc)] {})
/-- The three scorers, with another text for `VMRanker::score`. -/
def Case.withRanker (c : Case) (text : Bridge.Rs) : Shown :=
  summary (stagedFn c.services published [("VMRanker", rankerWith c.services text)]
    [pipelineV [OutcomeProof.Built.enc ⟨false, false⟩], c.query.enc, .list (c.posts.map Post.enc)] {})
/-- The published texts. -/
def Case.run (c : Case) : Shown := c.with published

/-! ## Requests -/

/-- A post without scores. -/
def fresh (i : Nat) : Post Float := { post := { tweet_id := i, author_id := 1 }, marks := { scores := {} } }
/-- A post with the scores of an earlier request, number 5. -/
def old (i : Nat) (x : Float) : Post Float := { fresh i with marks := { scores := { videoOpen := some x }, request := some 5, slot := some 3 } }
/-- A repost of `of`. -/
def repost (i of : Nat) : Post Float := { fresh i with post := { tweet_id := i, author_id := 2, retweeted_tweet_id := some of } }
def video (p : Post Float) : Post Float := { p with hasVideo := some true, media := some 1 }
def down : Reply (Except V V) := .gave (.error (.str "timeout"))

/-! ### No sequence, a switch, a reuse, a failure -/

/-- Two posts, one of them with scores from an earlier request. -/
def two : List (Post Float) := [old 1 0.5, fresh 2]
def unseen : Case := { posts := two, sequence := false }

/-- **Without a `scoring_sequence` all marks are gone**, also the earlier scores of post 1. Nobody is asked, and nothing is an error. -/
theorem unseen_run : unseen.run = ⟨.returned, [{ id := 1 }, { id := 2 }], []⟩ := by decide +kernel

/-- **A sequence without actions is not a missing one.** Phoenix is asked, and post 1 gets the new answer. Upstream makes such a sequence for a viewer
without history, if the lookup succeeds. -/
theorem empty_run : ({ unseen with sequence := true, empty := true, home := [(1, 0.25)] } : Case).run =
    ⟨.returned, [{ id := 1, opens := bits 0.25, request := some 77 }, { id := 2, request := some 77 }], [.home]⟩ := by decide +kernel

/-- What post 1 looks like if it keeps its marks. -/
def kept : List Seen := [{ id := 1, opens := bits 0.5, request := some 5, slot := some 3 }, { id := 2 }]

def failing : Case := { posts := two, phoenix := down }
/-- **If the call fails the earlier scores stay.** -/
theorem failed_run : failing.run = ⟨.returned, kept, [.home]⟩ := by decide +kernel
/-- They also stay if the scorer is off, by its decider switch or because the request reuses scores. Nobody is asked. -/
theorem off_run : ({ unseen with killed := true } : Case).run = ⟨.returned, kept, []⟩ ∧ ({ unseen with reuses := true } : Case).run = ⟨.returned, kept, []⟩ := by
  decide +kernel

/-! ### An answer -/

/-- Post 1, a repost of it, post 2, and a repost of 7, which the answer does not have. Post 1 has two picks, and 9 is the id of the repost. -/
def reposts : Case where
  posts := [fresh 1, repost 9 1, fresh 2, repost 8 7]
  home := [(1, 0.5), (9, 0.25), (2, 0.125)]
  picks := [⟨1, 0.5⟩, ⟨2, 0.4⟩, ⟨1, 0.3⟩, ⟨9, 0.2⟩]

/-- **A repost gets what the original gets.** What the answer has under the repost's own id is not used. The last of two picks counts. A post
that the answer does not have gets the default scores and no slot, but it has the new `prediction_request_id` like the others. -/
theorem reposts_run : reposts.run = ⟨.returned, [{ id := 1, opens := bits 0.5, request := some 77, slot := some 2 },
    { id := 9, opens := bits 0.5, request := some 77, slot := some 2 }, { id := 2, opens := bits 0.125, request := some 77, slot := some 1 },
    { id := 8, request := some 77 }], [.home]⟩ := by decide +kernel

/-- Zero, infinity and NaN pass. -/
theorem odd_run : ({ posts := [fresh 1, fresh 2, fresh 3], home := [(1, 0), (2, 1/0), (3, 0/0)] } : Case).run.posts.map (·.opens) =
    [bits 0, bits (1/0), bits (0/0)] := by decide +kernel

/-- An empty list: Phoenix is asked all the same. -/
theorem nobody_run : ({ posts := [] } : Case).run = ⟨.returned, [], [.home]⟩ := by decide +kernel

/-! ### No list at all -/

/-- Phoenix never comes back. -/
theorem silent_run : ({ posts := two, phoenix := .silent } : Case).run = ⟨.silent, [], [.home]⟩ := by decide +kernel
/-- The request has no candidate set, and `candidate_sets[0]` panics. -/
theorem panic_run : ({ posts := two, sets := false } : Case).run = ⟨.panicked, [], []⟩ := by decide +kernel

/-! ### The immersive scores -/

/-- A video with old scores, a video that Phoenix gives no `video_open_score`, a post that is no video, and a video with an immersive score. -/
def videos : Case where
  posts := [video (old 1 0.5), video (old 2 0.5), fresh 3, { video (fresh 4) with immersive := some { videoOpen := some 0.75 } }]
  home := [(1, 0.25), (3, 0.5), (4, 0.5)]
  video := [(1, 0.125), (2, 0.125), (4, 0.125)]
  carousel := true

/-- Only post 1 is asked about. Post 4 keeps its score. **Post 2 is not asked about, because Phoenix has just taken its `video_open_score`.** -/
theorem videos_run : videos.run = ⟨.returned, [{ id := 1, opens := bits 0.25, request := some 77, immersive := some (bits 0.125) },
    { id := 2, request := some 77 }, { id := 3, opens := bits 0.5, request := some 77 },
    { id := 4, opens := bits 0.5, request := some 77, immersive := some (bits 0.75) }], [.home, .videos [1]]⟩ := by decide +kernel

/-- **Without a sequence nobody is asked for videos either**, although posts 1 and 2 came with a `video_open_score`. -/
theorem videos_unseen_run : ({ videos with sequence := false } : Case).run =
    ⟨.returned, [{ id := 1 }, { id := 2 }, { id := 3 }, { id := 4, immersive := some (bits 0.75) }], []⟩ := by decide +kernel

/-- With reused scores Phoenix is not asked for the feed, but both videos are asked about. -/
theorem videos_reused_run : ({ videos with reuses := true } : Case).run = ⟨.returned, [
    { id := 1, opens := bits 0.5, request := some 5, slot := some 3, immersive := some (bits 0.125) },
    { id := 2, opens := bits 0.5, request := some 5, slot := some 3, immersive := some (bits 0.125) }, { id := 3 },
    { id := 4, immersive := some (bits 0.75) }], [.videos [1, 2]]⟩ := by decide +kernel

/-- The second call fails. What Phoenix wrote first stays. -/
theorem videos_failed_run : ({ videos with immersive := down } : Case).run = ⟨.returned, [{ id := 1, opens := bits 0.25, request := some 77 },
    { id := 2, request := some 77 }, { id := 3, opens := bits 0.5, request := some 77 },
    { id := 4, opens := bits 0.5, request := some 77, immersive := some (bits 0.75) }], [.home, .videos [1]]⟩ := by decide +kernel

/-- **The second call never comes back.** There is no list, although Phoenix answered. -/
theorem videos_silent_run : ({ videos with immersive := .silent } : Case).run = ⟨.silent, [], [.home, .videos [1]]⟩ := by decide +kernel

/-! ### The attached ranking -/

/-- Phoenix sends a ranking for post 1. The ranker would answer something else. -/
def ranked : Case where
  posts := [fresh 1, fresh 2]
  vmRank := true
  vm := some ⟨"", [.bool true], .str "blob"⟩
  decoded := some [⟨1, 3, none, []⟩]
  ranking := true
  dns := [⟨1, 4, none, []⟩, ⟨2, 5, none, []⟩]

/-- **The attached ranking is used and the ranker is not asked**, not even for post 2, which has no row. That post has its local score. -/
theorem ranked_run : ranked.run = ⟨.returned, [{ id := 1, request := some 77, attached := true, score := bits 3 },
    { id := 2, request := some 77, attached := true, score := bits 7 }], [.home]⟩ := by decide +kernel

/-- **The two lookups differ.** Phoenix's marks go by the original id, the rows of a ranking by the post's own id. The repost 9 gets the
`video_open_score` of post 1, and it does not get the 3 that the ranking has for post 1.

This pair cannot reach the ranker in the Phoenix candidate pipeline: `RetweetDeduplicationFilter` leaves one post of each original. The
next examples have the repost alone. -/
theorem repost_ranked_run : ({ ranked with posts := [fresh 1, repost 9 1], home := [(1, 0.5)] } : Case).run =
    ⟨.returned, [{ id := 1, opens := bits 0.5, request := some 77, attached := true, score := bits 3 },
      { id := 9, opens := bits 0.5, request := some 77, attached := true, score := bits 7 }], [.home]⟩ := by decide +kernel

/-! ### A repost alone

The repost 9 of post 1 is the only post. Phoenix has `video_open_score` 0.5 for post 1. The local score is 7, a row for 1 has 3, and a row for
9 has 6. -/

/-- The repost with an attached ranking of these rows. -/
def lone (rows : List (Row Float)) : Case := { ranked with posts := [repost 9 1], home := [(1, 0.5)], decoded := some rows }
def forOriginal : Row Float := ⟨1, 3, none, []⟩
def forRepost : Row Float := ⟨9, 6, none, []⟩
/-- The same post without a ranking from Phoenix. The ranker itself answers these rows. -/
def loneAsked (rows : List (Row Float)) : Case := { lone [] with vm := none, dns := rows }
/-- The repost afterwards. -/
def loneSeen (attached : Bool) (score : Float) : List Seen := [{ id := 9, opens := bits 0.5, request := some 77, attached, score := bits score }]

/-- **A row for the original alone is not used.** The repost has the predictions of post 1 and its local 7. -/
theorem lone_original_run : (lone [forOriginal]).run = ⟨.returned, loneSeen true 7, [.home]⟩ := by decide +kernel
/-- **A row for the repost alone is used.** -/
theorem lone_repost_run : (lone [forRepost]).run = ⟨.returned, loneSeen true 6, [.home]⟩ := by decide +kernel
/-- With both rows, in either order, it has its own. Without any it has the local score. -/
theorem lone_both_run : ([[forOriginal, forRepost], [forRepost, forOriginal], []].map fun rows => (lone rows).run) =
    [⟨.returned, loneSeen true 6, [.home]⟩, ⟨.returned, loneSeen true 6, [.home]⟩, ⟨.returned, loneSeen true 7, [.home]⟩] := by decide +kernel
/-- The answer of the ranker itself is merged in the same way. -/
theorem lone_asked_run : ([[forOriginal], [forRepost], [forOriginal, forRepost]].map fun rows => (loneAsked rows).run) =
    [⟨.returned, loneSeen false 7, [.home, .ranker]⟩, ⟨.returned, loneSeen false 6, [.home, .ranker]⟩, ⟨.returned, loneSeen false 6, [.home, .ranker]⟩] := by
  decide +kernel
/-- **For predictions it is the other way round.** With an entry for 9 only, the repost has none. -/
theorem lone_predicted_run : ({ lone [forRepost] with home := [(9, 0.5)] } : Case).run =
    ⟨.returned, [{ id := 9, request := some 77, attached := true, score := bits 6 }], [.home]⟩ := by decide +kernel
/-- **A post that is no repost can miss too**, and the local score may be the higher or the lower one. Falling back is neither a penalty nor a
bonus as such. -/
theorem lone_plain_run : ({ lone [⟨4, 9, none, []⟩] with posts := [fresh 1] } : Case).run.posts.map (·.score) = [bits 7] ∧
    (lone [forRepost]).run.posts.map (·.score) = [bits 6] ∧ (lone [⟨9, 8, none, []⟩]).run.posts.map (·.score) = [bits 8] := by decide +kernel

/-! ### Rescored posts from the cache -/

/-- **The case in which a missing sequence matters.** The post comes from the cache and is scored again, so it has marks, and Phoenix's scorer is
on. They are lost without a sequence, and they stay if the call fails. -/
theorem rescored_run : ({ unseen with rescore := true, reuses := true } : Case).run = ⟨.returned, [{ id := 1 }, { id := 2 }], []⟩ ∧
    ({ failing with rescore := true, reuses := true } : Case).run = ⟨.returned, kept, [.home]⟩ := by decide +kernel

/-- An error, no bytes, bytes that mean nothing, or no ranking: nothing is attached and the ranker is asked. -/
theorem unranked_run : ([{ ranked with vm := some ⟨"bad", [.bool true], .str "blob"⟩ }, { ranked with vm := some ⟨"", [], .str "blob"⟩ },
      { ranked with decoded := none }, { ranked with vm := none }] : List Case).map Case.run =
    List.replicate 4 ⟨.returned, [{ id := 1, request := some 77, score := bits 4 }, { id := 2, request := some 77, score := bits 5 }], [.home, .ranker]⟩ := by
  decide +kernel

/-- Phoenix does not answer. The ranker is asked all the same, and both posts have a score. -/
theorem ranked_failed_run : ({ ranked with phoenix := down } : Case).run =
    ⟨.returned, [{ id := 1, score := bits 4 }, { id := 2, score := bits 5 }], [.home, .ranker]⟩ := by decide +kernel
end AttachProof.Examples
