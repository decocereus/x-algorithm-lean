import TopicFilterProof.Context
import TopicHydrationProof.Source

/-!
# What the hydrator is linked against, and what it should do

**Arbitrary inputs.**

* `Table` is `TopicFilteringOverrideMap::parse`: which overrides a parameter text gives. Nothing is assumed about it. If a topic is listed twice the first entry counts here. A
  `HashMap` has every key once, so that case does not occur in Rust.
* `Look` is one element of what `fetch` returned. Every list of them is allowed, also a shorter or longer one than the posts. Which of them the cache, the client and
  `decode_topics` give is not in the theorems. `checks/TopicHydration.py` runs those in compiled Rust.
* All other fields of a post, of the request and of its parameters.

**Written by hand.** `Bridge.eval` has no `iter_mut` and no `is_empty` of a map. They are given here, as linked functions. The variants of `TopicFilteringExperiment` are values
that differ in their names. `Arc` is not written.
-/
namespace TopicHydration
open Bridge
open TopicFilter (Ask Post Linked idV idsV postsV helper)
variable {F : Type}

/-! ## The inputs -/

/-- `TopicFilteringExperiment`. -/
inductive Kind
  | unfiltered | curatedV0 | curatedV0V1 | post90 | post75 | post50
  deriving DecidableEq, Repr

/-- `FilteredTopicsByExperiment`: one optional list for each experiment. -/
structure Answer where
  unfiltered : Option (List Int) := none
  curatedV0 : Option (List Int) := none
  curatedV0V1 : Option (List Int) := none
  post90 : Option (List Int) := none
  post75 : Option (List Int) := none
  post50 : Option (List Int) := none

/-- `Option<Option<Arc<FilteredTopicsByExperiment>>>`: what `fetch` has for one post. -/
inductive Look
  /-- `None`: the lookup failed. -/
  | failed
  /-- `Some(None)`: the lookup worked, and there is nothing for this post. -/
  | empty
  /-- `Some(Some(a))` -/
  | found (a : Answer)

/-- The request, as far as the hydrator and the filter read it. `id` and `overrides` are the parameters `TopicFilteringId` and `TopicFilteringOverrides`. -/
structure Request (F : Type) where
  topics : List Int
  excluded : List Int
  id : String
  overrides : String
  params : List (String × Val F) := []
  rest : List (String × Val F) := []

/-- `TopicFilteringOverrideMap::parse`, **arbitrary**. -/
abbrev Table := String → List (Int × Kind)

/-! ## What it should do -/

/-- `TopicFilteringExperiment::parse`: a text that names no experiment gives `Unfiltered`. -/
def Kind.parse (t : String) : Kind :=
  if t = "Unfiltered" then .unfiltered else if t = "CuratedV0" then .curatedV0 else if t = "CuratedV0V1" then .curatedV0V1
  else if t = "PostBased90Pct" then .post90 else if t = "PostBased75Pct" then .post75 else if t = "PostBased50Pct" then .post50 else .unfiltered

/-- The list of one experiment. -/
def Answer.labels (a : Answer) : Kind → Option (List Int)
  | .unfiltered => a.unfiltered
  | .curatedV0 => a.curatedV0
  | .curatedV0V1 => a.curatedV0V1
  | .post90 => a.post90
  | .post75 => a.post75
  | .post50 => a.post50

/-- `need_unfiltered`: whether the unfiltered labels are written beside the others. -/
def Kind.needs : Kind → Bool
  | .unfiltered => false
  | _ => true

/-- The override for one topic. -/
def override : List (Int × Kind) → Int → Option Kind
  | [], _ => none
  | (u, k) :: r, t => if u = t then some k else override r t
/-- The override of the first topic that has one. -/
def firstOverride (m : List (Int × Kind)) : List Int → Option Kind
  | [] => none
  | t :: ts => match override m t with
    | some k => some k
    | none => firstOverride m ts

/-- More than six topics, or any excluded one. -/
def Request.wide (q : Request F) : Bool := decide (6 < q.topics.length) || !q.excluded.isEmpty
/-- **The experiment whose labels are written.** -/
def chosen (table : Table) (q : Request F) : Kind :=
  if q.wide = true then .unfiltered else (firstOverride (table q.overrides) q.topics).getD (Kind.parse q.id)

/-- **One post after the hydrator.** -/
def write (k : Kind) (c : Post F) : Look → Post F
  | .failed => c
  | .empty => { c with filtered := none, unfiltered := none }
  | .found a => { c with filtered := a.labels k, unfiltered := if k.needs = true then a.unfiltered else none }

/-- **All posts after the hydrator.** A post without an element keeps what it had, and an element without a post is not used. -/
def hydrated (k : Kind) : List (Post F) → List Look → List (Post F)
  | [], _ => []
  | cs, [] => cs
  | c :: cs, v :: vs => write k c v :: hydrated k cs vs

/-! ## The values -/

def Kind.name : Kind → String
  | .unfiltered => "TopicFilteringExperiment::Unfiltered"
  | .curatedV0 => "TopicFilteringExperiment::CuratedV0"
  | .curatedV0V1 => "TopicFilteringExperiment::CuratedV0V1"
  | .post90 => "TopicFilteringExperiment::PostBased90Pct"
  | .post75 => "TopicFilteringExperiment::PostBased75Pct"
  | .post50 => "TopicFilteringExperiment::PostBased50Pct"
def Kind.val (k : Kind) : Val F := .ctor k.name []

/-- The variants, by the two names that the texts use. -/
def kinds : List (String × Val F) :=
  [("TopicFilteringExperiment::Unfiltered", Kind.unfiltered.val), ("TopicFilteringExperiment::CuratedV0", Kind.curatedV0.val),
    ("TopicFilteringExperiment::CuratedV0V1", Kind.curatedV0V1.val), ("TopicFilteringExperiment::PostBased90Pct", Kind.post90.val),
    ("TopicFilteringExperiment::PostBased75Pct", Kind.post75.val), ("TopicFilteringExperiment::PostBased50Pct", Kind.post50.val),
    ("Self::Unfiltered", Kind.unfiltered.val), ("Self::CuratedV0", Kind.curatedV0.val), ("Self::CuratedV0V1", Kind.curatedV0V1.val),
    ("Self::PostBased90Pct", Kind.post90.val), ("Self::PostBased75Pct", Kind.post75.val), ("Self::PostBased50Pct", Kind.post50.val)]

def Answer.enc (a : Answer) : Val F := .struct "FilteredTopicsByExperiment"
  [("unfiltered_topic_ids", optV idsV a.unfiltered), ("curated_v0_topic_ids", optV idsV a.curatedV0), ("curated_v0_v1_topic_ids", optV idsV a.curatedV0V1),
    ("post_based_90pct_topic_ids", optV idsV a.post90), ("post_based_75pct_topic_ids", optV idsV a.post75), ("post_based_50pct_topic_ids", optV idsV a.post50)]
/-- `Option<Arc<FilteredTopicsByExperiment>>` -/
def topicsV (o : Option Answer) : Val F := optV Answer.enc o
def Look.enc : Look → Val F
  | .failed => .none
  | .empty => .some (topicsV none)
  | .found a => .some (topicsV (some a))
def looksV (vs : List Look) : Val F := .list (vs.map Look.enc)

/-- What the filter reads of the request. The parameters are among the other fields. -/
def Request.ask (q : Request F) : Ask F where
  topics := q.topics
  excluded := q.excluded
  rest := ("params", .struct "Params" (("TopicFilteringId", .str q.id) :: ("TopicFilteringOverrides", .str q.overrides) :: q.params)) :: q.rest

def overrideV (e : Int × Kind) : Val F × Val F := (idV e.1, e.2.val)
/-- `TopicFilteringOverrideMap` -/
def overridesV (m : List (Int × Kind)) : Val F := .struct "TopicFilteringOverrideMap" [("overrides", .map (m.map overrideV))]
def selfV : Val F := .ctor "FilteredTopicsHydrator" []

/-! ## The linked functions -/

/-- `HashMap::is_empty`. -/
def mapEmpty : Linked F
  | [.val (.map es)], s => .ok (.bool es.isEmpty) s
  | _, _ => .stuck "is_empty"
/-- `iter_mut` of a slice: a `&mut` to each element, in order. -/
def iterMut (fm : FloatModel F) : Linked F
  | [.val (.ref l p)], s => need ((iterOf fm s (.ref l p)).map .list) s "iter_mut"
  | _, _ => .stuck "iter_mut"
def overridesFn (table : Table) : Linked F
  | [.val (.str raw)], s => .ok (overridesV (table raw)) s
  | _, _ => .stuck "TopicFilteringOverrideMap::parse"

/-- For the two functions of `candidate_features.rs`. -/
def featureCtx (fm : FloatModel F) : Ctx F where
  fm := fm
  consts := kinds
def parseFn (fm : FloatModel F) : Linked F := callFn (featureCtx fm) "Self" Src.parse
def labelsFn (fm : FloatModel F) : Linked F := callFn (featureCtx fm) "Self" Src.labelsFor

def resolveCtx (fm : FloatModel F) : Ctx F where
  fm := fm
  meths := [("is_empty", false, mapEmpty)]
def resolveFn (fm : FloatModel F) : Linked F := callFn (resolveCtx fm) "Self" Src.resolve

def experimentCtx (fm : FloatModel F) (table : Table) : Ctx F where
  fm := fm
  consts := kinds
  fns := [("TopicFilteringExperiment::parse", parseFn fm), ("TopicFilteringOverrideMap::parse", overridesFn table)]
  meths := [("is_bulk_topic_request", false, helper fm TopicFilter.Src.isBulkTopicRequest), ("has_excluded_topics", false, helper fm TopicFilter.Src.hasExcludedTopics),
    ("resolve", false, resolveFn fm)]
def experimentFn (fm : FloatModel F) (table : Table) : Linked F := callFn (experimentCtx fm table) "Self" Src.experiment

def enableCtx (fm : FloatModel F) : Ctx F where
  fm := fm
  meths := [("is_topic_request", false, helper fm TopicFilter.Src.isTopicRequest), ("has_excluded_topics", false, helper fm TopicFilter.Src.hasExcludedTopics)]

def applyCtx (fm : FloatModel F) (table : Table) : Ctx F where
  fm := fm
  consts := kinds
  fns := [("experiment", experimentFn fm table)]
  meths := [("iter_mut", true, iterMut fm), ("topic_ids_for_experiment", false, labelsFn fm)]

/-! ## The runs -/

/-- **`enable` of the hydrator, by a text.** `none` if the run panics or is stuck. -/
def runEnable (fm : FloatModel F) (text : Rs) (q : Request F) : Option (Val F) := run (enableCtx fm) text [selfV, q.ask.enc]

/-- **`experiment`, by a text.** -/
def runExperiment (fm : FloatModel F) (table : Table) (text : Rs) (q : Request F) : Option (Val F) := run (experimentCtx fm table) text [q.ask.enc]

/-- **`apply`, by a text**: what the slice `candidates` of the caller holds after the call. -/
def runApply (fm : FloatModel F) (table : Table) (text : Rs) (q : Request F) (cs : List (Post F)) (vals : List Look) : Option (Val F) :=
  match callFn (applyCtx fm table) "Self" text [.val selfV, .val q.ask.enc, .val (.ref 0 []), .val (looksV vals)] [("candidates", postsV cs)] with
  | .ok _ s => atLevel 0 s
  | _ => none

/-- **`apply` and then `filter`, by their texts.** The filter gets the value that `apply` left and the same request. -/
def runBoth (fm : FloatModel F) (table : Table) (T : TopicFilter.Topics) (stats : Bool) (hydrator filter : Rs) (q : Request F) (cs : List (Post F)) (vals : List Look) :
    Option (Val F) :=
  (runApply fm table hydrator q cs vals).bind fun posts => run (TopicFilter.ctx fm T stats) filter [TopicFilter.selfV, q.ask.enc, posts]

end TopicHydration
