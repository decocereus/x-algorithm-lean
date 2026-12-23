import FiveProof.Results
import AttachProof.Changed
import PageProof.Kernel

/-!
Requests on which the kernel runs all five parsed scorers and then the parsed `Selector::run`, on binary64. The answers of the services, the draws
and the switches are made up. They show what can happen. They do not say what the real services answer or how the switches are set.
-/
namespace FiveProof.Examples
open Bridge SelectorProof
open OutcomeProof (fieldOf Out)
open AttachProof.Examples (fresh repost bits float nat look Ask End)
open PageProof (isortV nthV)

abbrev V := Val Float

/-- A rough stand-in for `f64::exp`: 0 below -20 and 1 from there on. So posts with close scores are drawn alike. NaN stays NaN. -/
def step (x : Float) : Float := if x.isNaN then x else if x < -20 then 0 else 1

structure Case where
  /-- The posts, what Phoenix and the ranker answer, and the switches of the first three scorers. -/
  first : AttachProof.Examples.Case
  decode : Bool := false
  explore : Bool := false
  /-- `EnableRanking` -/
  ranking : Bool := true
  topK : Nat := 64
  draw : Nat → Float := fun _ => 0.5
  /-- How far the model follows a loop. More than there are posts. -/
  room : Nat := 9
  /-- `carousel_only` by id -/
  only : Nat → Bool := fun _ => false
  /-- `retrieval_sources` by id -/
  sources : Nat → List (Source Float) := fun _ => []
  /-- The `page_rl_exploration_prob` that each post comes with. -/
  prob : Option Float := none

def Case.posts (c : Case) : List (Whole Float) := c.first.posts.map fun p =>
  { post := { p with post := { p.post with rest := [] } }, more := { only := c.only p.id, sources := c.sources p.id, prob := c.prob } }

def Case.outer (c : Case) : Outer Float where
  A := { c.first.services with empty := { tweet_id := 0, author_id := 0, rest := [("page_rl_exploration_prob", .none)] } }
  exp := step
  draw := c.draw
  stable := isortV
  unstable := isortV
  nth := nthV
  fuel := c.room
  size := 8
  receiver := some none
  incr _ _ _ := some ()
  scoring _ := .unit
  carouselScore _ s := .ok (.flt 0) s
  probes := ⟨fun _ => some "TopKScoreSelector", fun _ => some "TopKScoreSelector", fun _ => some [], fun _ => some (), fun _ => some [], fun _ => some (),
    fun _ => some none, fun _ => some [], fun _ => some (), fun _ => some ()⟩

/-- The switches of the last two scorers and of `select` come first in the table. -/
def Case.query (c : Case) : AttachProof.Query Float :=
  let q := c.first.query
  { q with req := { q.req with base := { q.req.base with
    params := [("EnablePageDecodeRerank", .bool c.decode), ("EnableRanking", .bool c.ranking), ("EnablePageRlExploration", .bool c.explore), ("PageRlExplorationTemperature", .flt 0.2),
      ("PageRlExplorationTopK", usz c.topK), ("EnableVideoCarouselMoeSource", .bool false), ("EnablePhoenixMOESource", .bool false), ("EnableSidSource", .bool false),
      ("EnableVideoCarouselMoeOnly", .bool false), ("EnableVideoCarouselPopularOnly", .bool false), ("VideoCarouselExtraCandidates", usz 0)] ++ q.req.base.params
    rest := [("seen_carousel_video_ids", .set [])] } } }

/-! ## What is shown -/

/-- A post after the five scorers: id, `video_open_score`, slot, `score` and `page_rl_exploration_prob`. -/
structure Seen where
  id : Nat
  opens : Option UInt64 := none
  slot : Option Nat := none
  score : Option UInt64 := none
  prob : Option UInt64 := none
  deriving DecidableEq
def show_ (v : V) : Seen :=
  let s := look v
  { id := s.id, opens := s.opens, slot := s.slot, score := s.score, prob := float (fieldOf "page_rl_exploration_prob" v) }

/-- How the request ended, the list that the selector got, the ids in `selected` and `non_selected`, and who was asked. -/
structure Shown where
  how : End
  memory : List Seen := []
  selected : List Nat := []
  left : List Nat := []
  asked : List Ask := []
  deriving DecidableEq

def idsOf (f : String) (v : V) : List Nat := match fieldOf f v with
  | some (.list vs) => vs.map fun v => (look v).id
  | _ => []

/-- The last scorers in the order of the constructor. -/
def inOrder : List V := [OutcomeProof.Built.enc ⟨false, false⟩, PageProof.decoder, PageProof.explorer]

/-- The stage with the texts `t` for the first two scorers and the loop, and with the other scorers in the order `vs`. -/
def Case.stage (c : Case) (t : AttachProof.Texts) (vs : List V) : OutcomeProof.M Float V :=
  AttachProof.stagedFn c.outer.A t c.outer.lastThree [AttachProof.pipelineV vs, c.query.enc, .list (c.posts.map Whole.enc)]

def Case.request (c : Case) (t : AttachProof.Texts) (vs : List V) : OutcomeProof.M Float V := do
  let scored ← c.stage t vs
  c.outer.selectorRun [me, c.query.enc, scored, ctorV selectorStage]

/-- The whole request, with the list between the two parts shown as well. -/
def Case.with (c : Case) (t : AttachProof.Texts) (vs : List V) : Shown := match c.request t vs {} with
  | .ok v h => { how := .returned, selected := idsOf "selected" v, left := idsOf "non_selected" v, asked := AttachProof.Examples.asks h
                 memory := match c.stage t vs {} with | .ok (.list vs) _ => vs.map show_ | _ => [] }
  | .panic h => { how := .panicked, asked := AttachProof.Examples.asks h }
  | .never h => { how := .silent, asked := AttachProof.Examples.asks h }
  | .stuck _ => { how := .stuck }

/-- The published texts and order. -/
def Case.run (c : Case) : Shown := c.with AttachProof.published inOrder

/-- That is the request of the theorems. -/
theorem same_request (c : Case) : c.request AttachProof.published inOrder = c.outer.request ⟨false, false⟩ c.query c.posts := rfl

/-! ## One repost through all five stages

Post 9 is a repost of 1. Phoenix knows post 1, picks it first for the page, and sends a ranking in which 9 has the lowest score. -/

def journey : Case where
  first := { posts := [fresh 2, repost 9 1, fresh 3], vmRank := true, home := [(1, 0.5), (2, 0.25), (3, 0.125), (9, 0.75)]
             picks := [⟨1, 0.5⟩, ⟨3, 0.4⟩], vm := some ⟨"", [.bool true], .str "blob"⟩, decoded := some [⟨2, 4, none, []⟩, ⟨9, 1, none, []⟩, ⟨3, 2, none, []⟩] }
  decode := true

/-- **The repost is selected first.** It has the predictions and the slot of post 1, the score of its own row in the ranking, and then the best score of
the page, because its original was picked first. The ranker is not asked. Without the page decode it is last. -/
theorem journey_run : journey.run = ⟨.returned, [⟨2, bits 0.25, none, bits 1, none⟩, ⟨9, bits 0.5, some 0, bits 4, none⟩, ⟨3, bits 0.125, some 1, bits 2, none⟩],
      [9, 3, 2], [], [.home]⟩ ∧
    ({ journey with decode := false } : Case).run.selected = [2, 3, 9] := by decide +kernel

/-- **What the text and the order do.** If Phoenix's scorer looked the repost up under its own id, it would have no slot, and 3 would be first. If `VMRanker` ran
after the page decode, it would write its scores over the ones that were dealt, and the repost would be last. -/
theorem journey_changed :
    (journey.with (AttachProof.published.swap "phoenixScore" AttachProof.Edited.ownId) inOrder).selected = [3, 2, 9] ∧
    (journey.with AttachProof.published [PageProof.decoder, OutcomeProof.Built.enc ⟨false, false⟩, PageProof.explorer]).selected = [2, 3, 9] := by decide +kernel

/-! ## Ties -/

/-- 9 and 2 have the same score. The page puts 2 first. -/
def tied : Case := { journey with first := { journey.first with
  posts := [repost 9 1, fresh 2, fresh 3], picks := [⟨2, 0.5⟩, ⟨1, 0.4⟩], decoded := some [⟨2, 3, none, []⟩, ⟨9, 3, none, []⟩, ⟨3, 1, none, []⟩] } }

/-- **Equal scores hide the order of the page.** 2 has slot 0 and takes the best score, but 9 takes an equal one and is earlier in memory. -/
theorem tied_run : tied.run = ⟨.returned, [⟨9, bits 0.5, some 1, bits 3, none⟩, ⟨2, bits 0.25, some 0, bits 3, none⟩, ⟨3, bits 0.125, none, bits 1, none⟩],
    [9, 2, 3], [], [.home]⟩ := by decide +kernel

/-! ## Exploration -/

/-- No page decode. The exploration draws from the best two, 2 and 3, and takes 3 first. -/
def drawn : Case := { journey with decode := false, explore := true, topK := 2, draw := fun _ => 0.75 }
/-- **3 is selected first with the score of 2**, and both have a probability. With both switches on and a slot in the page, only the page decode deals. -/
theorem drawn_run : drawn.run = ⟨.returned, [⟨2, bits 0.25, none, bits 2, bits 1⟩, ⟨9, bits 0.5, some 0, bits 1, none⟩, ⟨3, bits 0.125, some 1, bits 4, bits 0.5⟩],
      [3, 2, 9], [], [.home]⟩ ∧
    ({ drawn with decode := true } : Case).run = journey.run := by decide +kernel

/-! ## All five scorers in one request -/

/-- What each of the five parsed `enable`s says, in the order of the constructor. -/
def Case.switches (c : Case) : List (Option Bool) :=
  let X := c.outer
  [(AttachProof.phoenixV, AttachProof.phoenix X.A), (AttachProof.immersiveV, AttachProof.immersive X.A), (OutcomeProof.Built.enc ⟨false, false⟩, AttachProof.ranker X.A),
    (PageProof.decoder, X.decoder), (PageProof.explorer, X.explorer)].map fun (v, s) => match s.enable [v, c.query.enc] {} with
      | .ok (.bool b) _ => some b
      | _ => none

/-- The `video_open_score` in the `immersive_scores` of each post after the five scorers. -/
def Case.immersed (c : Case) : List (Option UInt64) := match c.stage AttachProof.published inOrder {} with
  | .ok (.list vs) _ => vs.map fun v => (look v).immersive.join
  | _ => []

/-- Every switch is on. 3 is a video, so the second call to Phoenix is about it. No ranking is attached, so the ranker is asked. Each post comes with a
probability of 0.5 from before. -/
def everyone : Case where
  first := { posts := [fresh 2, repost 9 1, AttachProof.Examples.video (fresh 3)], carousel := true, home := [(1, 0.5), (2, 0.25), (3, 0.125)], video := [(3, 0.875)]
             picks := [⟨1, 0.5⟩, ⟨3, 0.4⟩], dns := [⟨2, 4, none, []⟩, ⟨9, 1, none, []⟩, ⟨3, 2, none, []⟩] }
  decode := true
  explore := true
  topK := 2
  draw := fun _ => 0.75
  prob := some 0.5

/-- **The five `score`s all run in this one request, and each leaves a trace**: the predictions, the immersive score of 3, the scores of the ranker, the best score
at the pick of the page, and no probability. The exploration finds a slot, so it draws nothing, and it still writes its empty probability. -/
theorem everyone_run : everyone.switches = [some true, some true, some true, some true, some true] ∧
    everyone.run = ⟨.returned, [⟨2, bits 0.25, none, bits 1, none⟩, ⟨9, bits 0.5, some 0, bits 4, none⟩, ⟨3, bits 0.125, some 1, bits 2, none⟩], [9, 3, 2], [], [.home, .videos [3], .ranker]⟩ ∧
    everyone.immersed = [none, none, bits 0.875] := by decide +kernel

/-- Phoenix picks no post for the page. -/
def unpicked : Case := { everyone with first := { everyone.first with picks := [] } }
/-- **All five run and the exploration draws.** The page decode finds no slot and changes no score. -/
theorem unpicked_run : unpicked.switches = [some true, some true, some true, some true, some true] ∧
    unpicked.run = ⟨.returned, [⟨2, bits 0.25, none, bits 2, bits 1⟩, ⟨9, bits 0.5, none, bits 1, none⟩, ⟨3, bits 0.125, none, bits 4, bits 0.5⟩], [3, 2, 9], [], [.home, .videos [3], .ranker]⟩ := by
  decide +kernel

def noPhoenix : Case := { everyone with first := { everyone.first with killed := true } }
def noImmersive : Case := { everyone with first := { everyone.first with carousel := false } }
def noRanker : Case := { everyone with ranking := false }
def noDecode : Case := { everyone with decode := false }
def noExplore : Case := { everyone with explore := false }

/-- **Each of the five matters in that request.** With one of them off, the request ends with other posts, other scores or another probability. -/
theorem each_matters :
    (noPhoenix.switches = [some false, some true, some true, some true, some true] ∧ noPhoenix.run.selected = [3, 2, 9] ∧ noPhoenix.run.asked = [.ranker]) ∧
    (noImmersive.switches = [some true, some false, some true, some true, some true] ∧ noImmersive.immersed = [none, none, none] ∧ noImmersive.run.asked = [.home, .ranker]) ∧
    (noRanker.switches = [some true, some true, some false, some true, some true] ∧ noRanker.run.memory.map (·.score) = [none, none, none] ∧ noRanker.run.selected = [2, 9, 3]) ∧
    (noDecode.switches = [some true, some true, some true, some false, some true] ∧ noDecode.run.selected = [3, 2, 9]) ∧
    (noExplore.switches = [some true, some true, some true, some true, some false] ∧ noExplore.run.memory.map (·.prob) = [bits 0.5, bits 0.5, bits 0.5] ∧ noExplore.run.selected = [9, 3, 2]) := by
  decide +kernel

/-! ## Other ends -/

/-- **A post for the carousel only can take the best score out of the page.** It is not selected, and `select` clears its score. -/
theorem only_run : ({ journey with only := (· == 9) } : Case).run.selected = [3, 2] ∧ ({ journey with only := (· == 9) } : Case).run.left = [9] := by decide +kernel

/-- **A post whose only source is the popular videos gets no place either, also with the carousel off.** With a second source it is selected first. -/
theorem source_run :
    let popular : Source Float := { served := TopKProof.popular }
    let own : Source Float := { served := "ServedType::ForYouInNetwork" }
    ({ journey with sources := fun i => if i = 9 then [popular] else [] } : Case).run.selected = [3, 2] ∧
    ({ journey with sources := fun i => if i = 9 then [popular] else [] } : Case).run.left = [9] ∧
    ({ journey with sources := fun i => if i = 9 then [popular, own] else [] } : Case).run.selected = [9, 3, 2] := by decide +kernel

/-- Phoenix fails: no slots, no predictions, and the ranker is asked. Phoenix never answers: no selection. -/
theorem failed_run : ({ journey with first := { journey.first with phoenix := AttachProof.Examples.down, dns := [⟨9, 9, none, []⟩] } } : Case).run =
      ⟨.returned, [⟨2, none, none, bits 7, none⟩, ⟨9, none, none, bits 9, none⟩, ⟨3, none, none, bits 7, none⟩], [9, 2, 3], [], [.home, .ranker]⟩ ∧
    ({ journey with first := { journey.first with phoenix := .silent } } : Case).run = { how := .silent, asked := [.home] } := by decide +kernel

/-- A ranking with a NaN for 9. -/
def broken : Case := { journey with first := { journey.first with decoded := some [⟨2, 4, none, []⟩, ⟨9, 0/0, none, []⟩, ⟨3, 2, none, []⟩] } }
/-- The score of each post after the five scorers. -/
def Case.scored (c : Case) : List (Option UInt64) := match c.stage AttachProof.published inOrder {} with
  | .ok (.list vs) _ => vs.map fun v => (look v).score
  | _ => []
/-- **A NaN in the ranking of Phoenix goes through `VMRanker` and both page scorers, and stops the request in the selector.** The page decode also compares the places, and
by them 4, NaN, 2 is in order. The selector compares only scores: 2 and 4 both count as equal to the NaN, and not to each other. -/
theorem nan_run : broken.run = { how := .panicked, asked := [.home] } ∧ broken.scored = [bits 2, bits 4, bits (0/0)] := by decide +kernel
end FiveProof.Examples
