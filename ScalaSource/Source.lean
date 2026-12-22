import ScalaSource.Syntax

/-!
SimClusters members from xai-org/x-algorithm at 706805eb64838b32149655d53aad106794f71122,
copied verbatim. `checks/SimClusters.py` compares every text with the published file.
Upstream excerpts: Apache-2.0. See THIRD_PARTY.md for notices.
Each command fails unless the kernel can parse the text.
-/
namespace ScalaSource

-- simclusters/simclusters_v2/common/CosineSimilarityUtil.scala
scala_item sumOfSquaresArray "  def sumOfSquaresArray(v: Array[Double]): Double = {
    v.foldLeft(0.0) { (sum, value) => sum + value * value }
  }"

-- simclusters/simclusters_v2/common/CosineSimilarityUtil.scala
scala_item normArray "  def normArray(v: Array[Double]): Double = {
    math.sqrt(sumOfSquaresArray(v))
  }"

-- simclusters/simclusters_v2/common/CosineSimilarityUtil.scala
scala_item logNormArray "  def logNormArray(v: Array[Double]): Double = {
    math.log(sumOfSquaresArray(v) + 1)
  }"

-- simclusters/simclusters_v2/common/CosineSimilarityUtil.scala
scala_item applyNormArray "  def applyNormArray(v: Array[Double], norm: Double): Array[Double] = {
    if (norm == 0) v else v.map(_ / norm)
  }"

-- simclusters/simclusters_v2/common/CosineSimilarityUtil.scala
scala_item dotProductForSorted "  def dotProductForSortedClusterAndScores(
    v1C: Array[Int],
    v1S: Array[Double],
    v2C: Array[Int],
    v2S: Array[Double]
  ): Double = {
    require(v1C.length == v1S.length)
    require(v2C.length == v2S.length)
    var i1 = 0
    var i2 = 0
    var product: Double = 0.0

    while (i1 < v1C.length && i2 < v2C.length) {
      if (v1C(i1) == v2C(i2)) {
        product += v1S(i1) * v2S(i2)
        i1 += 1
        i2 += 1
      } else if (v1C(i1) > v2C(i2)) {
        i2 += 1
      } else {
        i1 += 1
      }
    }
    product
  }"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item clusterIdSet "  lazy val clusterIdSet: Set[ClusterId] = sortedClusterIds.toSet"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item l2norm "  lazy val l2norm: Double = CosineSimilarityUtil.normArray(sortedScores)"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item logNorm "  lazy val logNorm: Double = CosineSimilarityUtil.logNormArray(sortedScores)"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item normalizedSortedScores "  lazy val normalizedSortedScores: Array[Double] =
    CosineSimilarityUtil.applyNormArray(sortedScores, l2norm)"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item getOrElse "  def getOrElse(clusterId: ClusterId, default: Double = 0.0): Double = {
    require(default >= 0.0)
    var i = 0
    while (i < sortedClusterIds.length) {
      val thisId = sortedClusterIds(i)
      if (clusterId == thisId) return sortedScores(i)
      if (thisId > clusterId) return default
      i += 1
    }
    default
  }"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item contains "  def contains(clusterId: ClusterId): Boolean = clusterIdSet.contains(clusterId)"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item cosineSimilarity "  def cosineSimilarity(another: SimClustersEmbedding): Double = {
    CosineSimilarityUtil.dotProductForSortedClusterAndScores(
      sortedClusterIds,
      normalizedSortedScores,
      another.sortedClusterIds,
      another.normalizedSortedScores)
  }"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item truncate "  def truncate(size: Int): SimClustersEmbedding = {
    if (clusterIds.length <= size) {
      this
    } else {
      val truncatedClusterIds = clusterIds.take(size)
      val truncatedScores = scores.take(size)
      val (sortedClusterIds, sortedScores) =
        truncatedClusterIds.zip(truncatedScores).sortBy(_._1).unzip

      DefaultSimClustersEmbedding(
        truncatedClusterIds,
        truncatedScores,
        sortedClusterIds,
        sortedScores)
    }
  }"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item order "  implicit val order: Ordering[(ClusterId, Double)] =
    (a: (ClusterId, Double), b: (ClusterId, Double)) => {
      b._2 compare a._2 match {
        case 0 => a._1 compare b._1
        case c => c
      }
    }"

-- simclusters/simclusters_v2/common/SimClustersEmbedding.scala
scala_item buildEmbedding "  private def buildDefaultSimClustersEmbedding(
    embedding: Iterable[(ClusterId, Double)],
    truncate: Option[Int] = None
  ): SimClustersEmbedding = {
    val truncatedIdAndScores = {
      val idsAndScores = embedding.filter(_._2 > 0.0).toArray.sorted(order)
      truncate match {
        case Some(t) => idsAndScores.take(t)
        case _ => idsAndScores
      }
    }

    if (truncatedIdAndScores.isEmpty) {
      EmptyEmbedding
    } else {
      val (clusterIds, scores) = truncatedIdAndScores.unzip
      val (sortedClusterIds, sortedScores) = truncatedIdAndScores.sortBy(_._1).unzip
      DefaultSimClustersEmbedding(clusterIds, scores, sortedClusterIds, sortedScores)
    }
  }"

-- simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala
scala_item maxResults "  val MaxNumResultsUpperBound = 1000"

-- simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala
scala_item maxAge "  final val MaxTweetCandidateAgeUpperBound = 175200"

-- simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala
scala_item initialSize "  final val InitialCandidateMapSize = 16384"

-- simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala
scala_item parseTweetId "  private def parseTweetId(embeddingId: SimClustersEmbeddingId): Option[TweetId] = {
    embeddingId.internalId match {
      case InternalId.TweetId(tweetId) =>
        Some(tweetId)
      case _ =>
        None
    }
  }"

-- simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala
scala_item annOriginal "  override def apply(
    sourceEmbedding: SimClustersEmbedding,
    sourceEmbeddingId: SimClustersEmbeddingId,
    config: SimClustersANNConfig,
    candidateScoresStat: Int => Unit,
    clusterTweetsMap: Map[ClusterId, Option[Seq[(TweetId, Double, Double)]]],
    clusterTweetsMapArray: Map[ClusterId, Option[Array[(TweetId, Double)]]],
    clusterDetailsMap: Map[String, Option[SimplifiedClusterDetails]]
  ): Seq[ScoredTweet] = {
    val now = Time.now
    val earliestTweetId =
      if (config.maxTweetCandidateAgeHours >= MaxTweetCandidateAgeUpperBound)
        0L
      else
        SnowflakeId.firstIdFor(now - Duration.fromHours(config.maxTweetCandidateAgeHours))
    val latestTweetId =
      SnowflakeId.firstIdFor(now - Duration.fromHours(config.minTweetCandidateAgeHours))

    val candidateScoresMap =
      new HashMap[TweetId, Double](InitialCandidateMapSize)
    val candidateNormalizationMap =
      new HashMap[TweetId, Double](InitialCandidateMapSize)
    val candidateFavSquaredL2NormMap =
      new HashMap[TweetId, Double](InitialCandidateMapSize)

    clusterTweetsMap.foreach {
      case (clusterId, Some(tweetScores)) if sourceEmbedding.contains(clusterId) =>
        val sourceClusterScore = sourceEmbedding.getOrElse(clusterId)

        for (i <- 0 until Math.min(tweetScores.size, config.maxTopTweetsPerCluster)) {
          val (tweetId, score, favSquaredL2Norm) = tweetScores(i)

          if (!parseTweetId(sourceEmbeddingId).contains(tweetId) &&
            tweetId >= earliestTweetId && tweetId <= latestTweetId) {
            candidateScoresMap.put(
              tweetId,
              candidateScoresMap.getOrElse(tweetId, 0.0) + score * sourceClusterScore)
            candidateNormalizationMap
              .put(tweetId, candidateNormalizationMap.getOrElse(tweetId, 0.0) + score * score)
            candidateFavSquaredL2NormMap.put(tweetId, favSquaredL2Norm)
          }
        }
      case _ => ()
    }

    candidateScoresStat(candidateScoresMap.size)

    val processedCandidateScores: Seq[(TweetId, Double)] = candidateScoresMap.map {
      case (candidateId, score) =>
        val processedScore = {
          config.annAlgorithm match {
            case ScoringAlgorithm.LogCosineSimilarity =>
              score / sourceEmbedding.logNorm / math.log(1 + candidateNormalizationMap(candidateId))
            case ScoringAlgorithm.CosineSimilarity =>
              score / sourceEmbedding.l2norm / math.sqrt(candidateNormalizationMap(candidateId))
            case ScoringAlgorithm.CosineSimilarityFavL2NormBased =>
              score / sourceEmbedding.l2norm / math.sqrt(
                math.max(
                  candidateNormalizationMap(candidateId),
                  candidateFavSquaredL2NormMap(candidateId)))
            case ScoringAlgorithm.CosineSimilarityFavL2NormBasedWithExploration =>
              val cosineScore =
                score / sourceEmbedding.l2norm / math.sqrt(candidateNormalizationMap(candidateId))
              val favL2NormScore = score / sourceEmbedding.l2norm / math.sqrt(
                math.max(
                  candidateNormalizationMap(candidateId),
                  candidateFavSquaredL2NormMap(candidateId)))
              if (cosineScore > config.minScore && favL2NormScore > cosineScore / math.sqrt(2)) {
                cosineScore
              } else {
                favL2NormScore
              }
            case ScoringAlgorithm.CosineSimilarityNoSourceEmbeddingNormalization =>
              score / math.sqrt(candidateNormalizationMap(candidateId))
            case ScoringAlgorithm.DotProduct => score
          }
        }
        candidateId -> processedScore
    }.toSeq

    processedCandidateScores
      .filter(_._2 >= config.minScore)
      .sortBy(-_._2)
      .take(Math.min(config.maxNumResults, MaxNumResultsUpperBound))
  }"

-- simclusters/simclustersann/candidate_source/OptimizedApproximateCosineSimilarity.scala
scala_item annOptimized "  override def apply(
    sourceEmbedding: SimClustersEmbedding,
    sourceEmbeddingId: SimClustersEmbeddingId,
    config: SimClustersANNConfig,
    candidateScoresStat: Int => Unit,
    clusterTweetsMap: Map[ClusterId, Option[Seq[(TweetId, Double, Double)]]] = Map.empty,
    clusterTweetsMapArray: Map[ClusterId, Option[Array[(TweetId, Double)]]] = Map.empty,
    clusterDetailsMap: Map[String, Option[SimplifiedClusterDetails]] = Map.empty
  ): Seq[ScoredTweet] = {
    val now = Time.now
    val earliestTweetId =
      if (config.maxTweetCandidateAgeHours >= MaxTweetCandidateAgeUpperBound)
        0L
      else
        SnowflakeId.firstIdFor(now - Duration.fromHours(config.maxTweetCandidateAgeHours))
    val latestTweetId =
      SnowflakeId.firstIdFor(now - Duration.fromHours(config.minTweetCandidateAgeHours))

    val candidateScoresMap = new java.util.HashMap[Long, (Double, Double)](InitialCandidateMapSize)

    val sourceTweetId = parseTweetId(sourceEmbeddingId).getOrElse(0L)

    clusterTweetsMap.foreach {
      case (clusterId, Some(tweetScores)) if sourceEmbedding.contains(clusterId) =>
        val sourceClusterScore = sourceEmbedding.getOrElse(clusterId)

        for (i <- 0 until Math.min(tweetScores.size, config.maxTopTweetsPerCluster)) {
          val (tweetId, score, _) = tweetScores(i)

          if (tweetId >= earliestTweetId &&
            tweetId <= latestTweetId &&
            tweetId != sourceTweetId) {

            val scores = candidateScoresMap.getOrDefault(tweetId, (0.0, 0.0))
            val newScores = (
              scores._1 + score * sourceClusterScore,
              scores._2 + score * score,
            )
            candidateScoresMap.put(tweetId, newScores)
          }
        }
      case _ => ()
    }

    candidateScoresStat(candidateScoresMap.size)

    val normFn: (Long, (Double, Double)) => (Long, Double) = config.annAlgorithm match {
      case ScoringAlgorithm.LogCosineSimilarity =>
        (candidateId: Long, score: (Double, Double)) =>
          candidateId -> score._1 / sourceEmbedding.logNorm / math.log(1 + score._2)
      case ScoringAlgorithm.CosineSimilarity =>
        (candidateId: Long, score: (Double, Double)) =>
          candidateId -> score._1 / sourceEmbedding.l2norm / math.sqrt(score._2)
      case ScoringAlgorithm.CosineSimilarityNoSourceEmbeddingNormalization =>
        (candidateId: Long, score: (Double, Double)) =>
          candidateId -> score._1 / math.sqrt(score._2)
      case ScoringAlgorithm.DotProduct =>
        (candidateId: Long, score: (Double, Double)) => (candidateId, score._1)
    }

    val scoredTweets: java.util.ArrayList[(Long, Double)] =
      new java.util.ArrayList(candidateScoresMap.size)

    val it = candidateScoresMap.entrySet().iterator()
    while (it.hasNext) {
      val mapEntry = it.next()
      val normedScore = normFn(mapEntry.getKey, mapEntry.getValue)
      if (normedScore._2 >= config.minScore)
        scoredTweets.add(normedScore)
    }
    import scala.collection.JavaConverters._

    scoredTweets.asScala
      .sortBy(-_._2)
      .take(Math.min(config.maxNumResults, MaxNumResultsUpperBound))
  }"

-- simclusters/simclustersann/candidate_source/ExperimentalApproximateCosineSimilarity.scala
scala_item clusterRatio "  private def getClusterDetailsBasedFilteringRatio(
    clusterId: String,
    clusterDetailsMap: Map[String, Option[SimplifiedClusterDetails]]
  ): Double = {
    clusterDetailsMap.getOrElse(clusterId, None) match {
      case Some(clusterDetails) =>
        val numUsersWithNonZeroFollowScore = clusterDetails.numUsersWithNonZeroFollowScore
        val numUsersWithAnyNonZeroScore = clusterDetails.numUsersWithAnyNonZeroScore
        if (numUsersWithAnyNonZeroScore > 0) {
          numUsersWithNonZeroFollowScore.toDouble / numUsersWithAnyNonZeroScore
        } else {
          0.0
        }
      case None =>
        0.0
    }
  }"

-- simclusters/simclustersann/candidate_source/ExperimentalApproximateCosineSimilarity.scala
scala_item annExperimental "  override def apply(
    sourceEmbedding: SimClustersEmbedding,
    sourceEmbeddingId: SimClustersEmbeddingId,
    config: SimClustersANNConfig,
    candidateScoresStat: Int => Unit,
    clusterTweetsMap: Map[ClusterId, Option[Seq[(TweetId, Double, Double)]]] = Map.empty,
    clusterTweetsMapArray: Map[ClusterId, Option[Array[(TweetId, Double)]]] = Map.empty,
    clusterDetailsMap: Map[String, Option[SimplifiedClusterDetails]] = Map.empty
  ): Seq[ScoredTweet] = {
    val now = Time.now
    val earliestTweetId =
      if (config.maxTweetCandidateAgeHours >= MaxTweetCandidateAgeUpperBound)
        0L
      else
        SnowflakeId.firstIdFor(now - Duration.fromHours(config.maxTweetCandidateAgeHours))
    val latestTweetId =
      SnowflakeId.firstIdFor(now - Duration.fromHours(config.minTweetCandidateAgeHours))

    val candidateScoresMap = new java.util.HashMap[Long, Scores](InitialCandidateMapSize)
    val sourceTweetId = parseTweetId(sourceEmbeddingId).getOrElse(0L)

    clusterTweetsMap.foreach {
      case (clusterId, Some(tweetScores)) =>
        val shouldProcessCluster =
          if (config.isClusterDetailBasedFilteringEnabled.getOrElse(false)) {
            val ratio = getClusterDetailsBasedFilteringRatio(clusterId.toString, clusterDetailsMap)
            ratio >= config.clusterDetailBasedThreshold.getOrElse(0.0)
          } else {
            true
          }

        if (shouldProcessCluster) {
          val sourceClusterScore = sourceEmbedding.getOrElse(clusterId)
          for (i <- 0 until Math.min(tweetScores.size, config.maxTopTweetsPerCluster)) {
            val (tweetId, score, favSquaredL2Norm) = tweetScores(i)
            if (tweetId >= earliestTweetId &&
              tweetId <= latestTweetId &&
              tweetId != sourceTweetId) {
              val scores = candidateScoresMap.get(tweetId)
              if (scores == null) {
                val scorePair = new Scores(
                  score = score * sourceClusterScore,
                  norm = score * score,
                  favSquaredL2Norm = favSquaredL2Norm
                )
                candidateScoresMap.put(tweetId, scorePair)
              } else {
                scores.score = scores.score + (score * sourceClusterScore)
                scores.norm = scores.norm + (score * score)
                scores.favSquaredL2Norm = favSquaredL2Norm
              }
            }
          }
        }
      case _ => ()
    }

    candidateScoresStat(candidateScoresMap.size)

    val normFn: (Long, Scores) => (Long, Double) = config.annAlgorithm match {
      case ScoringAlgorithm.LogCosineSimilarity =>
        (candidateId: Long, score: Scores) =>
          (
            candidateId,
            score.score / sourceEmbedding.logNorm / math.log(1 + score.norm)
          )
      case ScoringAlgorithm.CosineSimilarity =>
        (candidateId: Long, score: Scores) =>
          (
            candidateId,
            score.score / sourceEmbedding.l2norm / math.sqrt(score.norm)
          )
      case ScoringAlgorithm.CosineSimilarityFavL2NormBased =>
        (candidateId: Long, score: Scores) =>
          (
            candidateId,
            score.score / sourceEmbedding.l2norm / math.sqrt(
              math.max(score.norm, score.favSquaredL2Norm))
          )
      case ScoringAlgorithm.CosineSimilarityFavL2NormBasedWithExploration =>
        (candidateId: Long, score: Scores) =>
          val cosineScore =
            score.score / sourceEmbedding.l2norm / math.sqrt(score.norm)
          val favL2NormScore = score.score / sourceEmbedding.l2norm / math.sqrt(
            math.max(score.norm, score.favSquaredL2Norm))
          if (cosineScore > config.minScore && favL2NormScore > cosineScore / config.engagementThreshold
              .getOrElse(Math.sqrt(2))) {
            (candidateId, cosineScore)
          } else {
            (candidateId, favL2NormScore)
          }
      case ScoringAlgorithm.CosineSimilarityNoSourceEmbeddingNormalization =>
        (candidateId: Long, score: Scores) =>
          (
            candidateId,
            score.score / math.sqrt(score.norm)
          )
      case ScoringAlgorithm.DotProduct =>
        (candidateId: Long, score: Scores) =>
          (
            candidateId,
            score.score
          )
    }

    import scala.collection.JavaConverters._

    val topKCollector = Comparators.greatest(
      Math.min(config.maxNumResults, MaxNumResultsUpperBound),
      CompareByScore
    )

    candidateScoresMap
      .entrySet().stream()
      .map[(Long, Double)]((e: java.util.Map.Entry[Long, Scores]) => normFn(e.getKey, e.getValue))
      .filter((s: (Long, Double)) => s._2 >= config.minScore)
      .collect(topKCollector)
      .asScala
  }"

-- simclusters/simclusters_v2/summingbird/common/ThriftDecayedValueMonoid.scala
scala_item decayPlus "  override def plus(x: ThriftDecayedValue, y: ThriftDecayedValue): ThriftDecayedValue = {
    DecayedValueImplicits.toThrift(
      decayedValueMonoid
        .plus(DecayedValueImplicits.toThrift.invert(x), DecayedValueImplicits.toThrift.invert(y))
    )
  }"

-- simclusters/simclusters_v2/summingbird/common/ThriftDecayedValueMonoid.scala
scala_item decayBuild "  def build(value: Double, timeInMs: Double): ThriftDecayedValue = {
    DecayedValueImplicits.toThrift(
      DecayedValue.build(value, timeInMs, halfLifeInMs)
    )
  }"

-- simclusters/simclusters_v2/summingbird/common/ThriftDecayedValueMonoid.scala
scala_item decayTo "  def decayToTimestamp(
    thriftDecayedValue: ThriftDecayedValue,
    timestampInMs: Double
  ): ThriftDecayedValue = {
    this.plus(thriftDecayedValue, this.build(0.0, timestampInMs))
  }"

-- simclusters/simclusters_v2/summingbird/common/EntityUtil.scala
scala_item updateScore "  def updateScoreWithLatestTimestamp(score: Scores, timeInMs: Long): Scores = {
    score.copy(
      favClusterNormalized8HrHalfLifeScore = score.favClusterNormalized8HrHalfLifeScore.map {
        decayedValue => thriftDecayedValueMonoid.decayToTimestamp(decayedValue, timeInMs)
      },
      followClusterNormalized8HrHalfLifeScore = score.followClusterNormalized8HrHalfLifeScore.map {
        decayedValue => thriftDecayedValueMonoid.decayToTimestamp(decayedValue, timeInMs)
      }
    )
  }"

-- simclusters/simclusters_v2/summingbird/common/SimClustersInterestedInUtil.scala
scala_item buildCluster "  def buildClusterWithScores(
    clusterScores: Seq[(ClusterId, InterestedInScores)],
    timeInMs: Double,
    favScoreThresholdForUserInterest: Double
  )(
    implicit thriftDecayedValueMonoid: ThriftDecayedValueMonoid
  ): ClustersWithScores = {
    val scoresMap = clusterScores.collect {
      case (clusterId, InterestedInScores(favScore, _, _, clusterNormalizedLogFavScore))
          if favScore >= favScoreThresholdForUserInterest =>
        val favClusterNormalized8HrHalfLifeScoreOpt =
          Some(thriftDecayedValueMonoid.build(clusterNormalizedLogFavScore, timeInMs))

        clusterId -> Scores(favClusterNormalized8HrHalfLifeScore =
          favClusterNormalized8HrHalfLifeScoreOpt)
    }.toMap

    if (scoresMap.nonEmpty) {
      ClustersWithScores(Some(scoresMap))
    } else {
      EmptyClustersWithScores
    }
  }"

-- simclusters/simclusters_v2/summingbird/common/Monoids.scala
scala_item mergeTopK "    def mergeTwoTopKMapWithDecayedValues[T](
      a: Option[collection.Map[T, ThriftDecayedValue]],
      b: Option[collection.Map[T, ThriftDecayedValue]],
      topK: Int,
      threshold: Double
    )(
      implicit thriftDecayedValueMonoid: ThriftDecayedValueMonoid
    ): Option[collection.Map[T, ThriftDecayedValue]] = {

      if (a.isEmpty || a.exists(_.isEmpty)) {
        return b
      }

      if (b.isEmpty || b.exists(_.isEmpty)) {
        return a
      }

      val latestScaledTime = (a.get.view ++ b.get.view).map {
        case (_, scores) =>
          scores.scaledTime
      }.max

      val decayedValueWithLatestScaledTime = ThriftDecayedValue(0.0, latestScaledTime)

      val merged = mutable.HashMap[T, ThriftDecayedValue]()

      a.foreach {
        _.foreach {
          case (k, v) =>
            val decayedScores = thriftDecayedValueMonoid
              .plus(v, decayedValueWithLatestScaledTime)

            if (decayedScores.value > threshold) {
              merged += k -> decayedScores
            }
        }
      }

      b.foreach {
        _.foreach {
          case (k, v) =>
            val decayedScores = thriftDecayedValueMonoid
              .plus(v, decayedValueWithLatestScaledTime)

            if (decayedScores.value > threshold) {
              if (!merged.contains(k)) {
                merged += k -> decayedScores
              } else {
                if (decayedScores.value > merged(k).value) {
                  merged.update(k, decayedScores)
                }
              }
            }
        }
      }

      if (merged.size > topK * 1.2) {
        Some(
          merged.toSeq
            .sortBy { case (_, scores) => scores.value * -1 }
            .take(topK)
            .toMap
        )
      } else {
        Some(merged)
      }
    }"

-- simclusters/simclusters_v2/summingbird/common/Monoids.scala
scala_item mergeClusterScores "    def mergeClusterScoresWithUpdateTimes[Key](
      x: Seq[(Key, Double)],
      xUpdatedAtMs: Long,
      y: Seq[(Key, Double)],
      yUpdatedAtMs: Long,
      halfLifeMs: Long,
      topK: Int,
      threshold: Double
    ): Seq[(Key, Double)] = {
      val latestUpdate = math.max(xUpdatedAtMs, yUpdatedAtMs)
      val decayedValueForLatestTime = DecayedValue.build(0.0, latestUpdate, halfLifeMs)

      val merged = mutable.HashMap[Key, Double]()

      x.foreach {
        case (key, score) =>
          val decayedScore = Implicits.decayedValueMonoid
            .plus(
              DecayedValue.build(score, xUpdatedAtMs, halfLifeMs),
              decayedValueForLatestTime
            ).value
          if (decayedScore > threshold)
            merged += key -> decayedScore
      }

      y.foreach {
        case (key, score) =>
          val decayedScore = Implicits.decayedValueMonoid
            .plus(
              DecayedValue.build(score, yUpdatedAtMs, halfLifeMs),
              decayedValueForLatestTime
            ).value
          if (decayedScore > threshold)
            merged.get(key) match {
              case Some(existingValue) =>
                if (decayedScore > existingValue)
                  merged += key -> decayedScore
              case None =>
                merged += key -> decayedScore
            }
      }

      merged.toSeq
        .sortBy(-_._2)
        .take(topK)
    }"

end ScalaSource
