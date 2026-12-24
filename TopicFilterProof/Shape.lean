import CarouselSelectionProof.Take
import TopicFilterProof.Context

/-!
# The trees of the published texts

The definitions name the parts of the parsed `enable` and `filter`. `filter_shape` and `enable_shape` are equations between them and the parsed items, so a change of the
published text breaks them. A program wrote the definitions from the text. That program is not trusted, since the kernel checks both equations.
-/
namespace TopicFilter
open Bridge

/-- `Some(candidate_topics)`, and the test after it. -/
def someLabels : Rs := .call (.path "Some") (.cons (.var "candidate_topics") .nil)
def nonEmpty : Rs := .not (.mcall (.var "candidate_topics") "is_empty" .nil .nil)

/-- `&c.filtered_topic_ids` -/
def labelsOf : Rs := .addr (.field (.var "c") "filtered_topic_ids")

/-- `(Vec<_>, Vec<_>)` -/
def twoLists : Rs := .tup (.cons (.ty "Vec" (.cons (.ty "_" .nil) .nil)) (.cons (.ty "Vec" (.cons (.ty "_" .nil) .nil)) .nil))

/-- `(kept, removed)` -/
def bothLists : Rs := .tup (.cons (.var "kept") (.cons (.var "removed") .nil))

/-- `HashSet<i64>` -/
def idSet : Rs := .ty "HashSet" (.cons (.ty "i64" .nil) .nil)

/-- The three questions about the request. -/
def isTopic : Rs := .mcall (.var "query") "is_topic_request" .nil .nil
def isBulk : Rs := .mcall (.var "query") "is_bulk_topic_request" .nil .nil
def hasExcluded : Rs := .mcall (.var "query") "has_excluded_topics" .nil .nil

/-- `query_topic_ids` and `expanded` -/
def wantedTree : Rs := .mcall (.mcall (.mcall (.field (.var "query") "topic_ids") "iter" .nil .nil) "copied" .nil .nil) "collect" .nil .nil
def expandedTree : Rs := .call (.var "TopicIdExpansion::expand") (.cons (.addr (.var "query_topic_ids")) .nil)

/-- A bulk request: `all(|tid| excluded.contains(tid))`, the question about a post, and the split. -/
def allGone : Rs := .mcall (.mcall (.var "candidate_topics") "iter" .nil .nil) "all" .nil (.cons (.clos (.cons (.var "tid") .nil) (.mcall (.var "excluded")
  "contains" .nil (.cons (.var "tid") .nil))) .nil)
def bulkBody : Rs := .mtch labelsOf (.cons (.arm someLabels nonEmpty (.blk (.cons (.not allGone) .nil))) (.cons (.arm .wild .nil (.bool true)) .nil))
def bulkSplit : Rs := .mcall (.mcall (.var "candidates") "into_iter" .nil .nil) "partition" .nil (.cons (.clos (.cons (.var "c") .nil) bulkBody) .nil)
def everyTree : Rs := .call (.var "TopicIdExpansion::all_production_topic_ids") .nil
def goneTree : Rs := .mcall (.mcall (.mcall (.var "all_topic_ids") "difference" .nil (.cons (.addr (.var "expanded")) .nil)) "copied" .nil .nil) "collect" .nil .nil
def bulkBlock : Rs := .blk (.cons (.letS (.var "all_topic_ids") .nil everyTree .nil) (.cons (.letS (.var "excluded") idSet goneTree .nil) (.cons (.letS bothLists
  twoLists bulkSplit .nil) (.cons bothLists .nil))))

/-- An ordinary request: the map of supertopics. -/
def superPair : Rs := .tup (.cons (.var "tid") (.cons (.call (.var "TopicIdExpansion::expand_supertopic") (.cons (.var "tid") .nil)) .nil))
def superTree : Rs := .mcall (.mcall (.mcall (.field (.var "query") "topic_ids") "iter" .nil .nil) "map" .nil (.cons (.clos (.cons (.var "tid") .nil) superPair)
  .nil)) "collect" .nil .nil

/-- What counts as topic `tid`. -/
def labelArms : Rs := .cons (.arm (.call (.path "Some") (.cons (.var "ids") .nil)) .nil (.var "ids")) (.cons (.arm (.path "None") .nil (.call (.var
  "slice::from_ref") (.cons (.addr (.var "tid")) .nil))) .nil)
def labelTree : Rs := .mtch (.call (.var "TopicIdExpansion::category_ids") (.cons (.var "tid") .nil)) labelArms

/-- A filtered label counts as `tid`. -/
def pathTree : Rs := .mcall (.mcall (.var "exp_topics") "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var "et") .nil) (.mcall (.var "tid_expanded") "contains"
  .nil (.cons (.var "et") .nil))) .nil)

/-- An unfiltered label counts as `tid`, and a filtered one as its supertopic. -/
def superGet : Rs := .mcall (.var "supertopic_expanded") "get" .nil (.cons (.addr (.var "tid")) .nil)
def unfHas : Rs := .mcall (.mcall (.var "unf_topics") "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var "ut") .nil) (.mcall (.var "tid_expanded") "contains"
  .nil (.cons (.var "ut") .nil))) .nil)
def expHas : Rs := .mcall (.mcall (.var "exp_topics") "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var "et") .nil) (.mcall (.var "st_ids") "contains" .nil
  (.cons (.var "et") .nil))) .nil)
def superBlock : Rs := .blk (.cons (.letS (.var "unf_has_topic") .nil unfHas .nil) (.cons (.letS (.var "exp_has_supertopic") .nil expHas .nil) (.cons (.and (.var
  "unf_has_topic") (.var "exp_has_supertopic")) .nil)))
def bySuper : Rs := .ite (.letc (.call (.path "Some") (.cons (.var "st_ids") .nil)) superGet) superBlock (.blk (.cons (.bool false) .nil))

/-- The question about one topic. -/
def topicBody : Rs := .blk (.cons (.letS (.var "tid_expanded") .nil labelTree .nil) (.cons (.letS (.var "path1") .nil pathTree .nil) (.cons (.ite (.var "path1")
  (.blk (.cons (.semi (.ret (.bool true))) .nil)) (.tup .nil)) (.cons bySuper .nil))))
def expTree : Rs := .mcall (.mcall (.field (.var "c") "filtered_topic_ids") "as_deref" .nil .nil) "unwrap_or" .nil (.cons (.addr (.arr .nil)) .nil)
def unfTree : Rs := .mcall (.mcall (.field (.var "c") "unfiltered_topic_ids") "as_deref" .nil .nil) "unwrap_or" .nil (.cons (.addr (.arr .nil)) .nil)
def anyTopic : Rs := .mcall (.mcall (.field (.var "query") "topic_ids") "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var "tid") .nil) topicBody) .nil)

/-- The question about a post. -/
def ordinaryBody : Rs := .blk (.cons (.letS (.var "exp_topics") .nil expTree .nil) (.cons (.letS (.var "unf_topics") .nil unfTree .nil) (.cons anyTopic .nil)))
def ordinarySplit : Rs := .mcall (.mcall (.var "candidates") "into_iter" .nil .nil) "partition" .nil (.cons (.clos (.cons (.var "c") .nil) ordinaryBody) .nil)
def ordinaryBlock : Rs := .blk (.cons (.letS (.var "supertopic_expanded") (.ty "HashMap" (.cons (.ty "i64" .nil) (.cons idSet .nil))) superTree .nil) (.cons (.letS
  bothLists twoLists ordinarySplit .nil) (.cons bothLists .nil)))

/-- The first statement. -/
def topicBlock : Rs := .blk (.cons (.letS (.var "query_topic_ids") idSet wantedTree .nil) (.cons (.letS (.var "expanded") .nil expandedTree .nil) (.cons (.ite isBulk
  bulkBlock ordinaryBlock) .nil)))
def plainBlock : Rs := .blk (.cons (.tup (.cons (.var "candidates") (.cons (.arr .nil) .nil))) .nil)
def firstTree : Rs := .ite isTopic topicBlock plainBlock

/-- The excluded topics: the metric. -/
def countBody : Rs := .blk (.cons (.letS (.var "tid_str") .nil (.mcall (.var "tid") "to_string" .nil .nil) .nil) (.cons (.semi (.mcall (.var "receiver") "incr" .nil
  (.cons (.path "EXCLUDED_TOPIC_METRIC") (.cons (.addr (.arr (.cons (.tup (.cons (.str "topic_id") (.cons (.addr (.var "tid_str")) .nil))) .nil))) (.cons (.int 1 "")
  .nil))))) .nil))
def countTree : Rs := .ite (.letc (.call (.path "Some") (.cons (.var "receiver") .nil)) (.call (.var "global_stats_receiver") .nil)) (.blk (.cons (.forE (.var "tid")
  (.addr (.field (.var "query") "excluded_topic_ids")) countBody) .nil)) (.tup .nil)
def excludedTree : Rs := .mcall (.mcall (.mcall (.field (.var "query") "excluded_topic_ids") "iter" .nil .nil) "copied" .nil .nil) "collect" .nil .nil
def moreTree : Rs := .call (.var "TopicIdExpansion::expand") (.cons (.addr (.var "excluded_ids")) .nil)
def ownTree : Rs := .mcall (.var "excluded_expanded") "extend" .nil (.cons (.addr (.var "excluded_ids")) .nil)

/-- The question about a post, and the split. -/
def anyExcluded : Rs := .mcall (.mcall (.var "candidate_topics") "iter" .nil .nil) "any" .nil (.cons (.clos (.cons (.var "tid") .nil) (.mcall (.var
  "excluded_expanded") "contains" .nil (.cons (.var "tid") .nil))) .nil)
def exclusionBody : Rs := .mtch labelsOf (.cons (.arm someLabels nonEmpty (.not anyExcluded)) (.cons (.arm .wild .nil (.bool false)) .nil))
def exclusionSplit : Rs := .mcall (.mcall (.var "kept") "into_iter" .nil .nil) "partition" .nil (.cons (.clos (.cons (.var "c") .nil) exclusionBody) .nil)
def setKept : Rs := .assign (.var "kept") (.var "new_kept")
def addRemoved : Rs := .mcall (.var "removed") "extend" .nil (.cons (.var "new_removed") .nil)
def exclusionBlock : Rs := .blk (.cons countTree (.cons (.letS (.var "excluded_ids") idSet excludedTree .nil) (.cons (.letS (.bindMut "excluded_expanded") .nil
  moreTree .nil) (.cons (.semi ownTree) (.cons (.letS (.tup (.cons (.var "new_kept") (.cons (.var "new_removed") .nil))) twoLists exclusionSplit .nil) (.cons (.semi
  setKept) (.cons (.semi addRemoved) .nil)))))))
def secondTree : Rs := .ite hasExcluded exclusionBlock (.tup .nil)

/-- `FilterResult { kept, removed }` -/
def resultTree : Rs := .struct "FilterResult" (.cons (.init "kept" (.var "kept")) (.cons (.init "removed" (.var "removed")) .nil)) .nil
def filterBody : Rs := .blk (.cons (.letS (.tup (.cons (.bindMut "kept") (.cons (.bindMut "removed") .nil))) .nil firstTree .nil) (.cons secondTree (.cons resultTree
  .nil)))

/-- The signatures. -/
def filterParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil))) (.cons (.param
  (.var "candidates") (.ty "Vec" (.cons (.ty "PostCandidate" .nil) .nil))) .nil))
def postResult : Rs := .ty "FilterResult" (.cons (.ty "PostCandidate" .nil) .nil)
def enableParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil))) .nil)
def enableBody : Rs := .blk (.cons (.or isTopic hasExcluded) .nil)

/-- **The published text of `filter`.** -/
theorem filter_shape : Src.filter = .fn "filter" filterParams postResult filterBody := by kernel_rfl
/-- **The published text of `enable`.** -/
theorem enable_shape : Src.enable = .fn "enable" enableParams (.ty "bool" .nil) enableBody := by kernel_rfl

end TopicFilter
