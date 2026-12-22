#!/usr/bin/env python3
"""Check that ScalaSource/Source.lean embeds the published SimClusters Scala verbatim.

    python3 -B checks/SimClusters.py /path/to/x-algorithm
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
V2, ANN = "simclusters/simclusters_v2/", "simclusters/simclustersann/candidate_source/"
COS, EMB = V2 + "common/CosineSimilarityUtil.scala", V2 + "common/SimClustersEmbedding.scala"
SB = V2 + "summingbird/common/"

# Lean name, upstream file, first line of the member.
ITEMS = [
    ("sumOfSquaresArray", COS, "  def sumOfSquaresArray(v: Array[Double]): Double = {"),
    ("normArray", COS, "  def normArray(v: Array[Double]): Double = {"),
    ("logNormArray", COS, "  def logNormArray(v: Array[Double]): Double = {"),
    ("applyNormArray", COS, "  def applyNormArray(v: Array[Double], norm: Double): Array[Double] = {"),
    ("dotProductForSorted", COS, "  def dotProductForSortedClusterAndScores("),
    ("clusterIdSet", EMB, "  lazy val clusterIdSet: Set[ClusterId] = sortedClusterIds.toSet"),
    ("l2norm", EMB, "  lazy val l2norm: Double = CosineSimilarityUtil.normArray(sortedScores)"),
    ("logNorm", EMB, "  lazy val logNorm: Double = CosineSimilarityUtil.logNormArray(sortedScores)"),
    ("normalizedSortedScores", EMB, "  lazy val normalizedSortedScores: Array[Double] ="),
    ("getOrElse", EMB, "  def getOrElse(clusterId: ClusterId, default: Double = 0.0): Double = {"),
    ("contains", EMB, "  def contains(clusterId: ClusterId): Boolean = clusterIdSet.contains(clusterId)"),
    ("cosineSimilarity", EMB, "  def cosineSimilarity(another: SimClustersEmbedding): Double = {"),
    ("truncate", EMB, "  def truncate(size: Int): SimClustersEmbedding = {"),
    ("order", EMB, "  implicit val order: Ordering[(ClusterId, Double)] ="),
    ("buildEmbedding", EMB, "  private def buildDefaultSimClustersEmbedding("),
    ("maxResults", ANN + "ApproximateCosineSimilarity.scala", "  val MaxNumResultsUpperBound = 1000"),
    ("maxAge", ANN + "ApproximateCosineSimilarity.scala", "  final val MaxTweetCandidateAgeUpperBound = 175200"),
    ("initialSize", ANN + "ApproximateCosineSimilarity.scala", "  final val InitialCandidateMapSize = 16384"),
    ("parseTweetId", ANN + "ApproximateCosineSimilarity.scala",
     "  private def parseTweetId(embeddingId: SimClustersEmbeddingId): Option[TweetId] = {"),
    ("annOriginal", ANN + "ApproximateCosineSimilarity.scala", "  override def apply("),
    ("annOptimized", ANN + "OptimizedApproximateCosineSimilarity.scala", "  override def apply("),
    ("clusterRatio", ANN + "ExperimentalApproximateCosineSimilarity.scala",
     "  private def getClusterDetailsBasedFilteringRatio("),
    ("annExperimental", ANN + "ExperimentalApproximateCosineSimilarity.scala", "  override def apply("),
    ("decayPlus", SB + "ThriftDecayedValueMonoid.scala",
     "  override def plus(x: ThriftDecayedValue, y: ThriftDecayedValue): ThriftDecayedValue = {"),
    ("decayBuild", SB + "ThriftDecayedValueMonoid.scala",
     "  def build(value: Double, timeInMs: Double): ThriftDecayedValue = {"),
    ("decayTo", SB + "ThriftDecayedValueMonoid.scala", "  def decayToTimestamp("),
    ("updateScore", SB + "EntityUtil.scala",
     "  def updateScoreWithLatestTimestamp(score: Scores, timeInMs: Long): Scores = {"),
    ("buildCluster", SB + "SimClustersInterestedInUtil.scala", "  def buildClusterWithScores("),
    ("mergeTopK", SB + "Monoids.scala", "    def mergeTwoTopKMapWithDecayedValues[T]("),
    ("mergeClusterScores", SB + "Monoids.scala", "    def mergeClusterScoresWithUpdateTimes[Key]("),
]


# Text that the Lean files describe without parsing it, and how often it occurs in the file.
PINS = [
    # `Link.lean` gives this comparator a meaning by hand.
    (ANN + "ExperimentalApproximateCosineSimilarity.scala", 1, """\
  private val CompareByScore: java.util.Comparator[(Long, Double)] =
    new java.util.Comparator[(Long, Double)] {
      override def compare(o1: (Long, Double), o2: (Long, Double)): Int = {
        java.lang.Double.compare(o1._2, o2._2)
      }
    }
"""),
    # A mutable record with these fields.
    (ANN + "ExperimentalApproximateCosineSimilarity.scala", 1,
     "  class Scores(var score: Double, var norm: Double, var favSquaredL2Norm: Double)\n"),
    # The only change to the library's hash map is its first size.
    (ANN + "ApproximateCosineSimilarity.scala", 1, """\
  private class HashMap[A, B](initSize: Int) extends mutable.HashMap[A, B] {
    override def initialSize: Int = initSize
  }
"""),
    # The scan gets the clusters of the cut embedding and the norm of the whole one.
    (ANN + "SimClustersANNCandidateSource.scala", 1, """\
      sourceEmbedding
        .truncate(config.maxScanClusters).getClusterIds()
        .toSet
"""),
    (ANN + "SimClustersANNCandidateSource.scala", 1, """\
      approximateCosineSimilarity(
        sourceEmbedding = sourceEmbedding,
"""),
    # A list update carries the post's new total: the stored value plus the change.
    (V2 + "summingbird/storm/TweetJob.scala", 1, """\
          (simClusterEntity, clusterBucket) -> clustersWithScoreMonoid.plus(
            oldValueOpt
              .map { oldValue =>
                oldValue.copy(
                  clustersToScore =
                    oldValue.clustersToScore.map(_.filterKeys(updatedClusterIds.contains))
                )
              }.getOrElse(clustersWithScoreMonoid.zero),
            deltaValue
          )
"""),
]

# Members that all three methods declare. The Lean copy comes from the first file.
SHARED = ["maxResults", "maxAge", "initialSize", "parseTweetId"]
METHODS = ["ApproximateCosineSimilarity", "OptimizedApproximateCosineSimilarity",
           "ExperimentalApproximateCosineSimilarity"]


def member(text, first):
    """The member whose first line is `first`. It ends at the matching indented brace."""
    lines = text.split("\n")
    (at,) = [i for i, line in enumerate(lines) if line == first]
    indent = first[:len(first) - len(first.lstrip())]
    # A member that fits on one line opens nothing.
    if not first.endswith(("{", "(", "=")):
        return first
    if first.endswith("=") and not lines[at + 1].endswith("{"):
        return "\n".join(lines[at:at + 2])
    close = indent + ("  }" if first.endswith("=") else "}")
    end = lines.index(close, at)
    return "\n".join(lines[at:end + 1])


def literal(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def render(source):
    """The commands that Source.lean must contain, in order."""
    return "\n".join(f"-- {path}\nscala_item {name} {literal(member((source / path).read_text(), first))}\n"
                     for name, path, first in ITEMS)


def main():
    source = Path(sys.argv[1])
    found = (ROOT / "ScalaSource/Source.lean").read_text()
    body = found[found.index("-- simclusters/"):found.index("\nend ScalaSource")]
    if body.strip() != render(source).strip():
        sys.exit("FAIL  ScalaSource/Source.lean differs from the published source")
    for path, count, text in PINS:
        if (source / path).read_text().count(text) != count:
            sys.exit(f"FAIL  {path} no longer contains:\n{text}")
    for name, _, first in ITEMS:
        texts = {member((source / ANN / f"{m}.scala").read_text(), first)
                 for m in METHODS} if name in SHARED else {""}
        if len(texts) != 1:
            sys.exit(f"FAIL  {name} differs between the three methods")
    print(f"{len(ITEMS)} Scala members embedded verbatim, {len(PINS)} other passages unchanged")


if __name__ == "__main__":
    main()
