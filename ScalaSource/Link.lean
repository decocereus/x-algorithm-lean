import ScalaSource.Semantics
import ScalaSource.Source

/-!
What the names in the embedded SimClusters members refer to.

Published members are linked to their own syntax trees. The following come from
libraries that the release does not contain, so their meaning here is an assumption:

* `Time.now` and `SnowflakeId.firstIdFor` are the unknowns `World.now` and
  `World.firstId`.
* `DecayedValue` and `DecayedValueMonoid` follow Algebird 0.13
  (`com/twitter/algebird/DecayedValue.scala`), and `DecayedValueImplicits.toThrift`
  copies the two fields.
* Thrift records have the fields their use shows.
* `CompareByScore` is `Double.compare` on the score. Its published text is an
  anonymous class, which is outside the fragment. `checks/SimClusters.py` pins it.
-/
namespace ScalaSource

structure World (F : Type) where
  fm : FloatModel F
  now : Int
  /-- `SnowflakeId.firstIdFor`, from milliseconds. -/
  firstId : Int → Int
  order : List (Val F × Val F) → List (Val F × Val F)
  ties : List (Val F) → List (Val F)

variable {F : Type}

def outOf : Res F (Val F) → Out F
  | .ok v _ => .ok v
  | .throw => .throw
  | _ => .stuck

/-! ## Algebird -/

def dv (x t : F) : Val F := .obj n%"DecayedValue" [(n%"value", .flt x), (n%"scaledTime", .flt t)]
def tdv (x t : F) : Val F :=
  .obj n%"ThriftDecayedValue" [(n%"value", .flt x), (n%"scaledTime", .flt t)]

/-- `DecayedValueMonoid(0.0).plus` on `(value, scaledTime)`. -/
def dvPlus (fm : FloatModel F) (x y : F × F) : F × F :=
  let (new, old) := bif fm.cmp x.2 y.2 == .lt then (y, x) else (x, y)
  let v := fm.add new.1 (fm.mul (fm.exp (fm.sub old.2 new.2)) old.1)
  bif fm.lt (fm.lit 0 1) (fm.abs v) then (v, new.2) else (fm.lit 0 1, fm.negInf)

/-- `DecayedValue.build(value, time, halfLife).scaledTime` -/
def scaled (fm : FloatModel F) (t h : F) : F := fm.div (fm.mul t (fm.log (fm.lit 20 1))) h

def toF (fm : FloatModel F) : Val F → Option F
  | .flt x => some x
  | .int _ n => some (fm.ofInt n)
  | _ => none

/-! ## Records -/

def recs : Nat → Option (List (Nat × Option (Val F))) := fun f =>
  bif f.beq n%"ThriftDecayedValue" then some [(n%"value", none), (n%"scaledTime", none)]
  else bif f.beq n%"Scores" then
    -- `new Scores` in the experimental file is a different, mutable class
    some [(n%"favClusterNormalized8HrHalfLifeScore", some .none),
          (n%"followClusterNormalized8HrHalfLifeScore", some .none)]
  else bif f.beq n%"ClustersWithScores" then some [(n%"clustersToScore", some .none)]
  else bif f.beq n%"DefaultSimClustersEmbedding" then
    some [(n%"clusterIds", none), (n%"scores", none), (n%"sortedClusterIds", none),
          (n%"sortedScores", none)]
  else none

/-- `class Scores(var score: Double, var norm: Double, var favSquaredL2Norm: Double)` -/
def recsExp : Nat → Option (List (Nat × Option (Val F))) := fun f =>
  bif f.beq n%"Scores" then
    some [(n%"score", none), (n%"norm", none), (n%"favSquaredL2Norm", none)]
  else none

/-! ## Links -/

/-- Library members only. -/
def lib (W : World F) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq n%"Time" && m.beq n%"now" then
    match as with | [] => .ok (.time W.now) | _ => .stuck
  else bif o.beq n%"SnowflakeId" && m.beq n%"firstIdFor" then
    match as with | [.time t] => .ok (.int true (W.firstId t)) | _ => .stuck
  else bif o.beq n%"DecayedValue" && m.beq n%"build" then
    match as with
    | [x, t, h] => match toF W.fm x, toF W.fm t, toF W.fm h with
      | some x, some t, some h => .ok (dv x (scaled W.fm t h))
      | _, _, _ => .stuck
    | _ => .stuck
  else bif o.beq n%"DecayedValueMonoid" && m.beq n%"plus" then
    match as with
    | [_, .obj _ [(_, .flt x), (_, .flt t)], .obj _ [(_, .flt y), (_, .flt u)]] =>
      let r := dvPlus W.fm (x, t) (y, u)
      .ok (dv r.1 r.2)
    | _ => .stuck
  else bif o.beq n%"DecayedValueImplicits" && m.beq n%"toThrift" then
    match as with
    | [] => .ok (.mod n%"toThrift")
    | [.obj _ [(_, .flt x), (_, .flt t)]] => .ok (tdv x t)
    | _ => .stuck
  else bif o.beq n%"toThrift" && m.beq n%"invert" then
    match as with
    | [.obj _ [(_, .flt x), (_, .flt t)]] => .ok (dv x t)
    | _ => .stuck
  else bif o.beq n%"Implicits" && m.beq n%"decayedValueMonoid" then
    match as with | [] => .ok (.obj n%"DecayedValueMonoid" []) | _ => .stuck
  else .stuck

def ctxOf (W : World F) (call : Nat → Nat → List (Val F) → Out F) : Ctx F :=
  { fm := W.fm, order := W.order, ties := W.ties, call := call, recs := recs }

def base (W : World F) : Ctx F := ctxOf W (lib W)

/-- `CosineSimilarityUtil`, whose members call each other. -/
def cos1 (W : World F) (w : Nat) : Ctx F := ctxOf W fun o m as =>
  bif o.beq 0 && m.beq n%"sumOfSquaresArray" then outOf (run (base W) 60 w sumOfSquaresArray [] as)
  else lib W o m as

def cosLib (W : World F) (w : Nat) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq n%"CosineSimilarityUtil" then
    bif m.beq n%"normArray" then outOf (run (cos1 W w) 60 w normArray [] as)
    else bif m.beq n%"logNormArray" then outOf (run (cos1 W w) 60 w logNormArray [] as)
    else bif m.beq n%"applyNormArray" then outOf (run (base W) 60 w applyNormArray [] as)
    else bif m.beq n%"dotProductForSortedClusterAndScores" then
      outOf (run (base W) 60 w dotProductForSorted [] as)
    else .stuck
  else lib W o m as

def cosCtx (W : World F) (w : Nat) : Ctx F := ctxOf W (cosLib W w)

/-- Members of `SimClustersEmbedding`. The receiver's fields are in scope. -/
def embLib (W : World F) (w : Nat) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq n%"SimClustersEmbedding" then
    match as with
    | .obj _ fs :: as =>
      bif m.beq n%"getOrElse" then
        -- the published default of the second parameter
        match as with
        | [k] => outOf (run (base W) 60 w getOrElse fs [k, .flt (W.fm.lit 0 1)])
        | as => outOf (run (base W) 60 w getOrElse fs as)
      else bif m.beq n%"contains" then outOf (run (base W) 60 w contains fs as)
      else .stuck
    | _ => .stuck
  else cosLib W w o m as

/-- What the three `apply` methods see. -/
def annLib (W : World F) (w : Nat) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq 0 then
    bif m.beq n%"MaxNumResultsUpperBound" then outOf (run (base W) 60 w maxResults [] as)
    else bif m.beq n%"MaxTweetCandidateAgeUpperBound" then outOf (run (base W) 60 w maxAge [] as)
    else bif m.beq n%"InitialCandidateMapSize" then outOf (run (base W) 60 w initialSize [] as)
    else bif m.beq n%"parseTweetId" then outOf (run (base W) 60 w parseTweetId [] as)
    else bif m.beq n%"getClusterDetailsBasedFilteringRatio" then
      outOf (run (base W) 60 w clusterRatio [] as)
    else bif m.beq n%"CompareByScore" then .ok .byScore
    else .stuck
  else embLib W w o m as

def annCtx (W : World F) (w : Nat) : Ctx F := ctxOf W (annLib W w)
def expCtx (W : World F) (w : Nat) : Ctx F := { annCtx W w with recs := recsExp }

/-! ## Members of `ThriftDecayedValueMonoid` and `TopKScoresUtils` -/

def monoidThis (halfLife : Int) : Env F :=
  [(n%"halfLifeInMs", .int true halfLife), (n%"decayedValueMonoid", .obj n%"DecayedValueMonoid" []),
   (n%"this", .obj n%"ThriftDecayedValueMonoid" [])]

def decay1 (W : World F) (halfLife : Int) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq n%"ThriftDecayedValueMonoid" then
    match as with
    | _ :: as =>
      bif m.beq n%"plus" then outOf (run (base W) 60 0 decayPlus (monoidThis halfLife) as)
      else bif m.beq n%"build" then outOf (run (base W) 60 0 decayBuild (monoidThis halfLife) as)
      else .stuck
    | _ => .stuck
  else lib W o m as

/-- `decayToTimestamp` calls the other two. -/
def decayLib (W : World F) (halfLife : Int) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq n%"ThriftDecayedValueMonoid" && m.beq n%"decayToTimestamp" then
    match as with
    | _ :: as => outOf (run (ctxOf W (decay1 W halfLife)) 60 0 decayTo (monoidThis halfLife) as)
    | _ => .stuck
  else bif o.beq 0 && m.beq n%"thriftDecayedValueMonoid" then
    match as with | [] => .ok (.obj n%"ThriftDecayedValueMonoid" []) | _ => .stuck
  else bif o.beq 0 && m.beq n%"EmptyClustersWithScores" then
    match as with
    | [] => .ok (.obj n%"ClustersWithScores" [(n%"clustersToScore", .none)])
    | _ => .stuck
  else decay1 W halfLife o m as

def decayCtx (W : World F) (halfLife : Int) : Ctx F := ctxOf W (decayLib W halfLife)

/-! ## Building an embedding -/

/-- What `buildDefaultSimClustersEmbedding` and `truncate` see. -/
def buildLib (W : World F) : Nat → Nat → List (Val F) → Out F := fun o m as =>
  bif o.beq 0 && m.beq n%"order" then
    match run (base W) 60 0 order [] as with
    | .ok f _ => .ok f
    | _ => .stuck
  else bif o.beq 0 && m.beq n%"EmptyEmbedding" then
    match as with
    | [] => .ok (.obj n%"DefaultSimClustersEmbedding" [(n%"clusterIds", .seq []),
        (n%"scores", .seq []), (n%"sortedClusterIds", .seq []), (n%"sortedScores", .seq [])])
    | _ => .stuck
  else lib W o m as

def buildCtx (W : World F) : Ctx F := ctxOf W (buildLib W)

/-! ## Encodings -/

/-- An embedding as published: ranked pairs, and the same pairs by cluster. -/
structure Emb (F : Type) where
  ranked : List (Int × F)
  sorted : List (Int × F)

def pairV (e : Int × F) : Val F := .tup [.int false e.1, .flt e.2]
def idsV (l : List (Int × F)) : Val F := .seq (l.map fun e => .int false e.1)
def scoresV (l : List (Int × F)) : Val F := .seq (l.map fun e => .flt e.2)

def sumSq (fm : FloatModel F) (l : List F) : F :=
  l.foldl (fun s x => fm.add s (fm.mul x x)) (fm.lit 0 1)
def Emb.l2 (fm : FloatModel F) (e : Emb F) : F := fm.sqrt (sumSq fm (e.sorted.map (·.2)))
def Emb.log (fm : FloatModel F) (e : Emb F) : F :=
  fm.log (fm.add (sumSq fm (e.sorted.map (·.2))) (fm.ofInt 1))

def Emb.normed (fm : FloatModel F) (e : Emb F) : List (Int × F) :=
  bif fm.eq (e.l2 fm) (fm.ofInt 0) then e.sorted
  else e.sorted.map fun p => (p.1, fm.div p.2 (e.l2 fm))

/-- The four arrays and the lazy members that the embedded code reads. -/
def embFields (fm : FloatModel F) (e : Emb F) : List (Nat × Val F) :=
  [(n%"clusterIds", idsV e.ranked), (n%"scores", scoresV e.ranked),
   (n%"sortedClusterIds", idsV e.sorted), (n%"sortedScores", scoresV e.sorted),
   (n%"clusterIdSet", .set (e.sorted.map fun e => .int false e.1)),
   (n%"l2norm", .flt (e.l2 fm)), (n%"logNorm", .flt (e.log fm)),
   (n%"normalizedSortedScores", scoresV (e.normed fm))]

def embV (fm : FloatModel F) (e : Emb F) : Val F := .obj n%"SimClustersEmbedding" (embFields fm e)

inductive Algo
  | logCosine | cosine | favL2 | favL2Explore | noSource | dot
  deriving DecidableEq, Repr

def Algo.name : Algo → Nat
  | .logCosine => n%"LogCosineSimilarity"
  | .cosine => n%"CosineSimilarity"
  | .favL2 => n%"CosineSimilarityFavL2NormBased"
  | .favL2Explore => n%"CosineSimilarityFavL2NormBasedWithExploration"
  | .noSource => n%"CosineSimilarityNoSourceEmbeddingNormalization"
  | .dot => n%"DotProduct"

structure Config (F : Type) where
  maxResults : Int
  minScore : F
  topPerCluster : Int
  maxAgeHours : Int
  minAgeHours : Int
  algo : Algo
  engagement : Option F := none
  filterClusters : Option Bool := none
  filterThreshold : Option F := none

def optV {α} (f : α → Val F) : Option α → Val F
  | some a => .some (f a)
  | none => .none

def configV (c : Config F) : Val F := .obj n%"SimClustersANNConfig"
  [(n%"maxNumResults", .int false c.maxResults), (n%"minScore", .flt c.minScore),
   (n%"maxTopTweetsPerCluster", .int false c.topPerCluster),
   (n%"maxTweetCandidateAgeHours", .int false c.maxAgeHours),
   (n%"minTweetCandidateAgeHours", .int false c.minAgeHours),
   (n%"annAlgorithm", .ctor c.algo.name),
   (n%"engagementThreshold", optV .flt c.engagement),
   (n%"isClusterDetailBasedFilteringEnabled", optV .bool c.filterClusters),
   (n%"clusterDetailBasedThreshold", optV .flt c.filterThreshold)]

/-- `Some(id)` for a tweet, `None` for any other source. -/
def sourceIdV (source : Option Int) : Val F :=
  .obj n%"SimClustersEmbeddingId" [(n%"internalId", match source with
    | some t => .obj n%"TweetId" [(n%"tweetId", .int true t)]
    | none => .obj n%"UserId" [(n%"userId", .int true 0)])]

/-- One entry of a cluster's list: tweet, score, stored squared norm. -/
structure Entry (F : Type) where
  tweet : Int
  score : F
  fav : F

def entryV (e : Entry F) : Val F := .tup [.int true e.tweet, .flt e.score, .flt e.fav]

/-- `clusterTweetsMap`, in its iteration order. -/
abbrev Index (F : Type) := List (Int × Option (List (Entry F)))

def indexV (ix : Index F) : Val F :=
  .map (ix.map fun c => (.int false c.1, optV (fun l => .seq (l.map entryV)) c.2))

/-- `clusterDetailsMap`: follow count and any-score count by cluster. -/
abbrev Details := List (Int × Option (Int × Int))

def detailsV (d : Details) : Val F :=
  .map (d.map fun c => (.text c.1, optV (fun p => .obj n%"SimplifiedClusterDetails"
    [(n%"numUsersWithNonZeroFollowScore", .int false p.1),
     (n%"numUsersWithAnyNonZeroScore", .int false p.2)]) c.2))

/-- The reply, `Seq[(Long, Double)]`. -/
def replyV (l : List (Int × F)) : Val F := .seq (l.map fun e => .tup [.int true e.1, .flt e.2])

def annArgs (fm : FloatModel F) (e : Emb F) (source : Option Int) (cfg : Config F) (ix : Index F)
    (d : Details) : List (Val F) :=
  [embV fm e, sourceIdV source, configV cfg, .sink, indexV ix, .map [], detailsV d]

end ScalaSource
