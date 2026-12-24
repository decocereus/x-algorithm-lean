import CarouselSelectionProof.Take
import TopicHydrationProof.Context

/-!
# The trees of the published texts

The definitions name the parts of the trees in `Source.lean`, as the reader leaves them. The theorems at the end are equations between them and those trees, so a change of a
published text breaks them. A program wrote the definitions from the texts. That program is not trusted, since the kernel checks the equations.
-/
namespace TopicHydration
open Bridge

/-- `let Some(topics) = topics else { continue; };` -/
def someTopics : Rs := .call (.path "Some") (.cons (.var "topics") .nil)
def skipBlock : Rs := .blk (.cons (.semi .cont) .nil)

/-- What the closure `topic_ids` gives for the variable `experiment`. -/
def labelsTree : Rs := .mcall (.mcall (.var "topics") "as_ref" .nil .nil) "and_then" .nil (.cons (.clos (.cons (.var "topics") .nil) (.mcall (.mcall (.var "topics")
  "topic_ids_for_experiment" .nil (.cons (.var "experiment") .nil)) "cloned" .nil .nil)) .nil)

/-- The closure called with `experiment`, and with `TopicFilteringExperiment::Unfiltered`. -/
def firstLabels : Rs := .blk (.cons (.letS (.var "experiment") .nil (.var "experiment") .nil) (.cons (.blk (.cons labelsTree .nil)) .nil))
def rawLabels : Rs := .blk (.cons (.letS (.var "experiment") .nil (.path "TopicFilteringExperiment::Unfiltered") .nil) (.cons (.blk (.cons labelsTree .nil)) .nil))

/-- What `unfiltered_topic_ids` gets. -/
def rawValue : Rs := .ite (.var "need_unfiltered") (.blk (.cons rawLabels .nil)) (.blk (.cons (.path "None") .nil))

/-- The two assignments. -/
def setFiltered : Rs := .assign (.field (.var "candidate") "filtered_topic_ids") firstLabels
def setUnfiltered : Rs := .assign (.field (.var "candidate") "unfiltered_topic_ids") rawValue

/-- One turn of the loop. -/
def turnBody : Rs := .blk (.cons (.letS someTopics .nil (.var "topics") skipBlock) (.cons (.semi setFiltered) (.cons (.semi setUnfiltered) .nil)))
def turnPat : Rs := .tup (.cons (.var "candidate") (.cons (.var "topics") .nil))
def pairsTree : Rs := .mcall (.mcall (.var "candidates") "iter_mut" .nil .nil) "zip" .nil (.cons (.var "values") .nil)

/-- The three statements of `apply`. -/
def experimentCall : Rs := .call (.var "experiment") (.cons (.var "query") .nil)
def needTree : Rs := .bin "!=" (.var "experiment") (.path "TopicFilteringExperiment::Unfiltered")
def applyBody : Rs := .blk (.cons (.letS (.var "experiment") .nil experimentCall .nil) (.cons (.letS (.var "need_unfiltered") .nil needTree .nil) (.cons (.forE
  turnPat pairsTree turnBody) .nil)))

/-- `experiment` -/
def isWide : Rs := .or (.mcall (.var "query") "is_bulk_topic_request" .nil .nil) (.mcall (.var "query") "has_excluded_topics" .nil .nil)
def defaultTree : Rs := .call (.var "TopicFilteringExperiment::parse") (.cons (.addr (.mcall (.field (.var "query") "params") "get" .nil (.cons (.path
  "TopicFilteringId") .nil))) .nil)
def overridesTree : Rs := .call (.var "TopicFilteringOverrideMap::parse") (.cons (.addr (.mcall (.field (.var "query") "params") "get" .nil (.cons (.path
  "TopicFilteringOverrides") .nil))) .nil)
def resolveCall : Rs := .mcall (.var "override_map") "resolve" .nil (.cons (.addr (.field (.var "query") "topic_ids")) (.cons (.var "default_experiment") .nil))
def experimentBody : Rs := .blk (.cons (.ite isWide (.blk (.cons (.semi (.ret (.path "TopicFilteringExperiment::Unfiltered"))) .nil)) (.tup .nil)) (.cons (.letS
  (.var "default_experiment") .nil defaultTree .nil) (.cons (.letS (.var "override_map") .nil overridesTree .nil) (.cons resolveCall .nil))))

/-- `resolve` -/
def noOverrides : Rs := .mcall (.field (.var "self") "overrides") "is_empty" .nil .nil
def lookupTree : Rs := .mcall (.field (.var "self") "overrides") "get" .nil (.cons (.addr (.var "tid")) .nil)
def overrideIf : Rs := .ite (.letc (.call (.path "Some") (.cons (.var "exp") .nil)) lookupTree) (.blk (.cons (.semi (.ret (.var "exp"))) .nil)) (.tup .nil)
def overrideTurn : Rs := .blk (.cons overrideIf .nil)
def overrideLoop : Rs := .forE (.var "tid") (.var "query_topic_ids") overrideTurn
def resolveBody : Rs := .blk (.cons (.ite noOverrides (.blk (.cons (.semi (.ret (.var "default"))) .nil)) (.tup .nil)) (.cons overrideLoop (.cons (.var "default")
  .nil)))

/-- `TopicFilteringExperiment::parse` -/
def parseArms : Rs := .cons (.arm (.str "Unfiltered") .nil (.path "Self::Unfiltered")) (.cons (.arm (.str "CuratedV0") .nil (.path "Self::CuratedV0")) (.cons (.arm
  (.str "CuratedV0V1") .nil (.path "Self::CuratedV0V1")) (.cons (.arm (.str "PostBased90Pct") .nil (.path "Self::PostBased90Pct")) (.cons (.arm (.str
  "PostBased75Pct") .nil (.path "Self::PostBased75Pct")) (.cons (.arm (.str "PostBased50Pct") .nil (.path "Self::PostBased50Pct")) (.cons (.arm .wild .nil (.path
  "Self::Unfiltered")) .nil))))))

/-- `topic_ids_for_experiment` -/
def labelArms : Rs := .cons (.arm (.var "it'") (.bin "==" (.var "it'") (.path "TopicFilteringExperiment::Unfiltered")) (.mcall (.field (.var "self")
  "unfiltered_topic_ids") "as_ref" .nil .nil)) (.cons (.arm (.var "it'") (.bin "==" (.var "it'") (.path "TopicFilteringExperiment::CuratedV0")) (.mcall (.field (.var
  "self") "curated_v0_topic_ids") "as_ref" .nil .nil)) (.cons (.arm (.var "it'") (.bin "==" (.var "it'") (.path "TopicFilteringExperiment::CuratedV0V1")) (.mcall
  (.field (.var "self") "curated_v0_v1_topic_ids") "as_ref" .nil .nil)) (.cons (.arm (.var "it'") (.bin "==" (.var "it'") (.path
  "TopicFilteringExperiment::PostBased90Pct")) (.mcall (.field (.var "self") "post_based_90pct_topic_ids") "as_ref" .nil .nil)) (.cons (.arm (.var "it'") (.bin "=="
  (.var "it'") (.path "TopicFilteringExperiment::PostBased75Pct")) (.mcall (.field (.var "self") "post_based_75pct_topic_ids") "as_ref" .nil .nil)) (.cons (.arm
  (.var "it'") (.bin "==" (.var "it'") (.path "TopicFilteringExperiment::PostBased50Pct")) (.mcall (.field (.var "self") "post_based_50pct_topic_ids") "as_ref" .nil
  .nil)) .nil)))))
def labelsForBody : Rs := .blk (.cons (.mtch (.var "experiment") labelArms) .nil)

/-- `enable` -/
def enableBody : Rs := .blk (.cons (.or (.mcall (.var "query") "is_topic_request" .nil .nil) (.mcall (.var "query") "has_excluded_topics" .nil .nil)) .nil)

/-- The signatures. -/
def enableParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil))) .nil)
def experimentParams : Rs := .cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil))) .nil
def applyParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query") (.addr (.ty "ScoredPostsQuery" .nil))) (.cons (.param
  (.var "candidates") (.addrMut (.arr (.cons (.ty "PostCandidate" .nil) .nil)))) (.cons (.param (.var "values") (.ty "Vec" (.cons (.ty "Option" (.cons (.ty "Topics"
  .nil) .nil)) .nil))) .nil)))
def parseParams : Rs := .cons (.param (.var "s") (.addr (.ty "str" .nil))) .nil
def labelsForParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "experiment") (.ty "TopicFilteringExperiment" .nil)) .nil)
def labelsForResult : Rs := .ty "Option" (.cons (.addr (.ty "Vec" (.cons (.ty "i64" .nil) .nil))) .nil)
def resolveParams : Rs := .cons (.param (.var "self") (.addr (.ty "Self" .nil))) (.cons (.param (.var "query_topic_ids") (.addr (.arr (.cons (.ty "i64" .nil)
  .nil)))) (.cons (.param (.var "default") (.ty "TopicFilteringExperiment" .nil)) .nil))

theorem experiment_shape : Src.experiment = .fn "experiment" experimentParams (.ty "TopicFilteringExperiment" .nil) experimentBody := by kernel_rfl
theorem apply_shape : Src.apply = .fn "apply" applyParams (.tup .nil) applyBody := by kernel_rfl
theorem parse_shape : Src.parse = .fn "parse" parseParams (.ty "Self" .nil) (.blk (.cons (.mtch (.var "s") parseArms) .nil)) := by kernel_rfl
theorem labelsFor_shape : Src.labelsFor = .fn "topic_ids_for_experiment" labelsForParams labelsForResult labelsForBody := by kernel_rfl
theorem resolve_shape : Src.resolve = .fn "resolve" resolveParams (.ty "TopicFilteringExperiment" .nil) resolveBody := by kernel_rfl
theorem enable_shape : Src.enable = .fn "enable" enableParams (.ty "bool" .nil) enableBody := by kernel_rfl

end TopicHydration
