import Bridge.Lemmas
import TopicFilterProof.Source

/-!
# What `TopicIdsFilter` is linked against, and what it should do

**Arbitrary inputs.** The four functions of `TopicIdExpansion` that the filter calls are the fields of `Topics`. Nothing is assumed about them, so the theorems hold for the
published tables and for any others. They are not read from their text here. `Tables.lean` names the published ones, as `Filters.lean` has them.

**Written by hand.** `Bridge.eval` has no `HashMap`, `HashSet::difference`, `as_deref`, `to_string` or statistics. They are given here, as linked functions. They are read
against the Rust documentation, and `checks/TopicFilter.py` compares runs with compiled Rust. That is no proof about the standard library.

A set is a list of its members. The list may have a member twice, and its order means nothing: the filter only asks a set for members, builds another set from it, or extends it.
-/
namespace TopicFilter
open Bridge
variable {F : Type}

/-! ## The inputs -/

/-- `TopicIdExpansion`, **arbitrary**. -/
structure Topics where
  /-- `expand`: the members of the set that it gives for this set. -/
  expand : List Int → List Int
  /-- `all_production_topic_ids`. -/
  production : List Int
  /-- `category_ids`. `none` is a topic outside its table. -/
  category : Int → Option (List Int)
  /-- `expand_supertopic`. -/
  supertopic : Int → List Int

/-- `PostCandidate`: the two label lists and any other fields. `none` is what a post has if no hydrator wrote to it. -/
structure Post (F : Type) where
  filtered : Option (List Int)
  unfiltered : Option (List Int)
  rest : List (String × Val F) := []

/-- `ScoredPostsQuery`: the two topic lists and any other fields. -/
structure Ask (F : Type) where
  topics : List Int
  excluded : List Int
  rest : List (String × Val F) := []

/-! ## What it should do -/

/-- The labels that count as topic `t`: its category, or itself. -/
def Topics.labels (T : Topics) (t : Int) : List Int := (T.category t).getD [t]

/-- `excluded` of a bulk request: a published topic that was not asked for. -/
def Topics.gone (T : Topics) (asked : List Int) (t : Int) : Bool := T.production.contains t && !(T.expand asked).contains t

/-- Whether a post with these labels answers topic `t` of an ordinary request. -/
def Topics.hit (T : Topics) (filtered unfiltered : List Int) (t : Int) : Bool :=
  filtered.any (T.labels t).contains || (unfiltered.any (T.labels t).contains && filtered.any (T.supertopic t).contains)

/-- More than six topics. -/
def bulkKeeps (T : Topics) (asked : List Int) : Option (List Int) → Bool
  | .some (a :: l) => !(a :: l).all (T.gone asked)
  | _ => true

/-- One to six topics. -/
def ordinaryKeeps (T : Topics) (asked : List Int) (filtered unfiltered : Option (List Int)) : Bool :=
  asked.any (T.hit (filtered.getD []) (unfiltered.getD []))

def firstKeeps (T : Topics) (asked : List Int) (c : Post F) : Bool :=
  if 6 < asked.length then bulkKeeps T asked c.filtered else ordinaryKeeps T asked c.filtered c.unfiltered

/-- Topics that the viewer excluded. -/
def exclusionKeeps (T : Topics) (excluded : List Int) : Option (List Int) → Bool
  | .some (a :: l) => !(a :: l).any (T.expand excluded ++ excluded).contains
  | _ => false

/-- Kept and removed, each in the order given. -/
def cut {α : Type} (keep : α → Bool) (cs : List α) : List α × List α := (cs.filter keep, cs.filter fun c => !keep c)

/-- After the topics of the request. -/
def byTopics (T : Topics) (q : Ask F) (cs : List (Post F)) : List (Post F) × List (Post F) :=
  if q.topics.isEmpty then (cs, []) else cut (firstKeeps T q.topics) cs

/-- After the excluded topics, which only see what was kept. -/
def byExclusion (T : Topics) (q : Ask F) (r : List (Post F) × List (Post F)) : List (Post F) × List (Post F) :=
  if q.excluded.isEmpty then r else
    ((cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1).1, r.2 ++ (cut (fun c => exclusionKeeps T q.excluded c.filtered) r.1).2)

/-- **Kept and removed, in order.** -/
def outcome (T : Topics) (q : Ask F) (cs : List (Post F)) : List (Post F) × List (Post F) := byExclusion T q (byTopics T q cs)

/-! ## The values -/

/-- An `i64`. -/
def idV (n : Int) : Val F := .int .i64 n
def idsV (l : List Int) : Val F := .list (l.map idV)
def setV (l : List Int) : Val F := .set (l.map idV)
def Post.enc (c : Post F) : Val F :=
  .struct "PostCandidate" (("filtered_topic_ids", optV idsV c.filtered) :: ("unfiltered_topic_ids", optV idsV c.unfiltered) :: c.rest)
def Ask.enc (q : Ask F) : Val F := .struct "ScoredPostsQuery" (("topic_ids", idsV q.topics) :: ("excluded_topic_ids", idsV q.excluded) :: q.rest)
def postsV (cs : List (Post F)) : Val F := .list (cs.map Post.enc)
def selfV : Val F := .ctor "TopicIdsFilter" []
/-- `FilterResult { kept, removed }`. -/
def resultV (r : List (Post F) × List (Post F)) : Val F := .struct "FilterResult" [("kept", postsV r.1), ("removed", postsV r.2)]

/-! ## The linked functions -/

abbrev Linked (F : Type) := List (Arg F) → Env F → Res F (Val F)

/-- The members of a set of `i64`. `none` if something else is in it. -/
def idsOf : List (Val F) → Option (List Int)
  | [] => .some []
  | .int .i64 n :: vs => (idsOf vs).map (n :: ·)
  | _ => .none

def expandFn (T : Topics) : Linked F
  | [.val (.set vs)], s => need ((idsOf vs).map fun l => setV (T.expand l)) s "expand"
  | _, _ => .stuck "expand"
def productionFn (T : Topics) : Linked F
  | [], s => .ok (setV T.production) s
  | _, _ => .stuck "all_production_topic_ids"
def supertopicFn (T : Topics) : Linked F
  | [.val (.int .i64 n)], s => .ok (setV (T.supertopic n)) s
  | _, _ => .stuck "expand_supertopic"
def categoryFn (T : Topics) : Linked F
  | [.val (.int .i64 n)], s => .ok (optV idsV (T.category n)) s
  | _, _ => .stuck "category_ids"

/-- `std::slice::from_ref`. -/
def fromRef : Linked F
  | [.val v], s => .ok (.list [v]) s
  | _, _ => .stuck "from_ref"

/-- `Option<Vec<T>>::as_deref`. A slice is written as its vector. -/
def asDeref : Linked F
  | [.val (.some (.list vs))], s => .ok (.some (.list vs)) s
  | [.val .none], s => .ok .none s
  | _, _ => .stuck "as_deref"

/-- `HashSet::difference`. It is an iterator with no order in Rust. The filter only collects it into a set. -/
def difference (fm : FloatModel F) : Linked F
  | [.val (.set a), .val (.set b)], s => if a.all (keysOk fm b) then .ok (.list (a.filter fun x => !containsV fm b x)) s else .stuck "difference"
  | _, _ => .stuck "difference"

/-- Of two pairs with one key the later one counts, as for `collect` into a `HashMap`. -/
def pick (later : Option (Val F)) (same : Bool) (v : Val F) : Option (Val F) :=
  match later, same with
  | .some w, _ => .some w
  | .none, true => .some v
  | .none, false => .none

/-- The value of key `k`. The outer `none`: not pairs, or keys that cannot be compared. -/
def lastOf (fm : FloatModel F) (k : Val F) : List (Val F) → Option (Option (Val F))
  | [] => .some .none
  | .tup [a, v] :: r => (valEq fm a k).bind fun same => (lastOf fm k r).map fun later => pick later same v
  | _ => .none

/-- `HashMap::get` on the pairs that were collected. -/
def mapGet (fm : FloatModel F) : Linked F
  | [.val (.list es), .val k], s => need ((lastOf fm k es).map (optV fun v => v)) s "get"
  | _, _ => .stuck "get"

/-- `extend` of a `Vec` with a `Vec`, and of a `HashSet` with a `HashSet`. -/
def joined : Val F → Val F → Option (Val F)
  | .list a, .list b => .some (.list (a ++ b))
  | .set a, .set b => .some (.set (a ++ b))
  | _, _ => .none
def extend (fm : FloatModel F) : Linked F
  | [.val (.ref l p), .val w], s =>
    (need ((readPl fm (l, p) s).bind fun v => (joined v w).bind fun u => writePl fm (l, p) u s) s "extend").bind fun s' _ => .ok .unit s'
  | _, _ => .stuck "extend"

/-- `i64::to_string`. Only the metric reads it. -/
def toText : Linked F
  | [.val (.int .i64 n)], s => .ok (.str (toString n)) s
  | _, _ => .stuck "to_string"

/-- `global_stats_receiver`, which gives a receiver or none. -/
def statsFn (on : Bool) : Linked F
  | [], s => .ok (if on then .some (.ctor "StatsReceiver" []) else .none) s
  | _, _ => .stuck "global_stats_receiver"

/-- `incr` of the receiver. It returns and changes no variable of the filter. What it records is not modelled. -/
def incr : Linked F
  | [.val (.ctor "StatsReceiver" []), .val (.str _), .val (.list _), .val (.int _ _)], s => .ok .unit s
  | _, _ => .stuck "incr"

/-- A helper of the query, by its text. -/
def helper (fm : FloatModel F) (text : Rs) : Linked F := callFn { fm } "Self" text

/-- What the filter is linked against. `stats`: whether there is a receiver. -/
def ctx (fm : FloatModel F) (T : Topics) (stats : Bool) : Ctx F where
  fm := fm
  consts := [("EXCLUDED_TOPIC_METRIC", .str "TopicIdsFilter.excluded_topic_id")]
  fns := [("TopicIdExpansion::expand", expandFn T), ("TopicIdExpansion::all_production_topic_ids", productionFn T),
    ("TopicIdExpansion::expand_supertopic", supertopicFn T), ("TopicIdExpansion::category_ids", categoryFn T),
    ("slice::from_ref", fromRef), ("global_stats_receiver", statsFn stats)]
  meths := [("is_topic_request", false, helper fm Src.isTopicRequest), ("is_bulk_topic_request", false, helper fm Src.isBulkTopicRequest),
    ("has_excluded_topics", false, helper fm Src.hasExcludedTopics), ("as_deref", false, asDeref), ("difference", false, difference fm),
    ("get", false, mapGet fm), ("to_string", false, toText), ("incr", false, incr), ("extend", true, extend fm)]

/-- **`enable`, by a text.** `none` if the run panics or is stuck. -/
def runEnable (fm : FloatModel F) (T : Topics) (stats : Bool) (text : Rs) (q : Ask F) : Option (Val F) := run (ctx fm T stats) text [selfV, q.enc]

/-- **`filter`, by a text.** -/
def runFilter (fm : FloatModel F) (T : Topics) (stats : Bool) (text : Rs) (q : Ask F) (cs : List (Post F)) : Option (Val F) :=
  run (ctx fm T stats) text [selfV, q.enc, postsV cs]

end TopicFilter
