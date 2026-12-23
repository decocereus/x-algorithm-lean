import AttachProof.Model

/-! The two scorers and the pipeline with any texts, to run altered ones. With the published texts it is `pipelineFn`. -/
namespace AttachProof
open Bridge (Rs Val)
open OutcomeProof (Fn)
variable {F : Type}

/-- A text for each name in `AttachProof/Source.lean`. `phoenixUpdate` and `immersiveUpdate` are in `OutcomeProof/Source.lean`. -/
abbrev Texts := String → Rs

def published : Texts
  | "phoenixEnable" => Src.phoenixEnable | "phoenixScore" => Src.phoenixScore | "rankedByRanker" => Src.rankedByRanker
  | "homeExcursion" => Src.homeExcursion | "continuousValues" => Src.continuousValues | "homeFuture" => Src.homeFuture
  | "immersiveEnable" => Src.immersiveEnable | "immersiveScore" => Src.immersiveScore | "carouselEnabled" => Src.carouselEnabled
  | "carouselWanted" => Src.carouselWanted | "ranksByImmersive" => Src.ranksByImmersive | "needsImmersive" => Src.needsImmersive
  | "carouselVideo" => Src.carouselVideo | "originalId" => Src.originalId | "pipelineScore" => Src.pipelineScore
  | "phoenixUpdate" => OutcomeProof.Src.phoenixUpdate | "immersiveUpdate" => OutcomeProof.Src.immersiveUpdate | "score" => OutcomeProof.Src.score
  | _ => .nil

/-- `t` with another text for `name`. -/
def Texts.swap (t : Texts) (name : String) (text : Rs) : Texts := fun n => if n = name then text else t n

def scorersOf (A : Services F) (t : Texts) : List (String × Scorer F) :=
  let f := fun (fns : List (String × Fn F)) name => callFn (base A fns) (t name)
  let original := f [] "originalId"
  [("PhoenixScorer", scorer A (f [("reuses_cached_scores", reusesFn A)] "phoenixEnable")
      (f [("get_original_tweet_id", original), ("ranked_by_ranker", f [] "rankedByRanker"), ("with_home_excursion_heads", f [] "homeExcursion"),
        ("continuous_values", f [] "continuousValues"), ("home_future_time_5m_secs", f [] "homeFuture")] "phoenixScore")
      (OutcomeProof.updateFn A.out (t "phoenixUpdate"))),
   ("ImmersiveVideoScorer", scorer A
      (f [("video_carousel::is_enabled", f [("is_wanted", f [] "carouselWanted")] "carouselEnabled"),
        ("video_carousel::ranks_by_immersive_scores", f [("needs_immersive_scores", f [] "needsImmersive")] "ranksByImmersive")] "immersiveEnable")
      (f [("get_original_tweet_id", original), ("video_carousel::is_carousel_video", f [] "carouselVideo")] "immersiveScore")
      (OutcomeProof.updateFn A.out (t "immersiveUpdate")))]

/-- The scorer stage with the texts `t`. -/
def stagedFn (A : Services F) (t : Texts) (more : List (String × Scorer F)) : Fn F :=
  let table := scorersOf A t ++ more
  callFn (base A [("enable", byName table Scorer.enable), ("run", byName table Scorer.run), ("update_all", byName table Scorer.updateAll)]) (t "pipelineScore")

/-- `VMRanker` with another text for `score`. An edit may use `unwrap_or`, which `OutcomeProof` does not have. -/
def rankerWith (A : Services F) (text : Rs) : Scorer F :=
  scorer A (OutcomeProof.callFn (OutcomeProof.base A.out []) OutcomeProof.Src.enable) (OutcomeProof.callFn (OutcomeProof.base A.out
    (OutcomeProof.linked A.out ++ [("unwrap_or", fun | [.some v, _] => pure v | [.none, d] => pure d | _ => OutcomeProof.stuck "unwrap_or")])) text)
    (OutcomeProof.updateFn A.out OutcomeProof.Src.update)

theorem staged_published (A : Services F) (more : List (String × Scorer F)) : stagedFn A published more = pipelineFn A more := rfl
end AttachProof
