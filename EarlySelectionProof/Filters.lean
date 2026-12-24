import EarlySelectionProof.Dedup
import Bridge.Filters2
import Activation
import PageProof.Score

/-!
The three filters that decide which copies and which out-of-network posts reach the scorers, each run from its parsed text on the posts that the scorers read.

`DropDuplicatesFilter` and `RetweetDeduplicationFilter` call the parsed `deduplicate`. `OONRetweetReplyFilter` calls the parsed `is_phoenix_home_retrieval`. The texts
are those of `Bridge.Src`. None of the three replaces `Filter::enable`, so the parsed default of the trait answers for them.
-/
namespace EarlySelectionProof
open Bridge SelectorProof
open PageProof (queryV)
open FiveProof (Whole queryFields)
variable {F : Type}
set_option linter.unusedSimpArgs false

/-! ## The parsed functions -/

/-- `DropDuplicatesFilter::filter` -/
def dropFn (fm : FloatModel F) := callFn (pctx fm [("deduplicate", dedupFn fm)]) "Self" Bridge.Src.dropDuplicatesFilter
/-- `RetweetDeduplicationFilter::filter` -/
def retweetFn (fm : FloatModel F) := callFn (pctx fm [("deduplicate", dedupFn fm)]) "Self" Bridge.Src.retweetDedupFilter
/-- `OONRetweetReplyFilter::filter` -/
def oonFn (fm : FloatModel F) := callFn (pctx fm [("is_phoenix_home_retrieval", phoenixFn fm)]) "Self" Bridge.Src.oonRetweetReplyFilter
/-- `Filter::enable`, as the trait has it. -/
def alwaysFn (fm : FloatModel F) := callFn { fm } "Self" Activation.Src.defaultFilter

theorem always_run (fm : FloatModel F) (fs : List (String × Val F)) (s : Env F) : alwaysFn fm [.val me, .val (queryV fs)] s = .ok (.bool true) s := by
  simp [alwaysFn, Activation.Src.defaultFilter, rust, me]

/-! ## The two that remove copies -/

section
variable (fm : FloatModel F) (fs : List (String × Val F)) (cs : List (Early F)) (s : Env F)

/-- **The parsed `DropDuplicatesFilter::filter`**, for any posts. -/
theorem drop_run : dropFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (firsts Early.id cs)) s := by
  simp [dropFn, Bridge.Src.dropDuplicatesFilter, rust, me]
  rw [deduplicate_run fm Early.id]
  · simp [rust]
  · intro c; simp [rust]

/-- **The parsed `RetweetDeduplicationFilter::filter`**, for any posts. -/
theorem retweet_run : retweetFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (firsts Early.original cs)) s := by
  simp [retweetFn, Bridge.Src.retweetDedupFilter, rust, me]
  rw [deduplicate_run fm Early.original]
  · simp [rust]
  · intro c; cases h : c.repost <;> simp [rust, Early.original, h]
end

/-! ## The one that looks at the network -/

/-- `is_phoenix_home_retrieval` -/
def Early.home (e : Early F) : Bool :=
  e.kind.served_type == some "ServedType::ForYouPhoenixRetrieval" || e.kind.served_type == some "ServedType::ForYouPhoenixRetrievalCold"

@[rust] theorem home_run (fm : FloatModel F) (e : Early F) (s : Env F) : phoenixFn fm [.val e.enc] s = .ok (.bool e.home) s := by
  simp [phoenixFn, rust, Bridge.Src.isPhoenixHomeRetrieval, Early.home]
  cases e.kind.served_type with
  | none => simp [rust]
  | some t =>
    simp [rust, ctorV]
    by_cases h : t = "ServedType::ForYouPhoenixRetrieval"
    · subst h; simp [rust]
    · by_cases h' : t = "ServedType::ForYouPhoenixRetrievalCold"
      · subst h'; simp [rust]
      · simp [rust, h, h']

/-- What the filter goes by. **An unknown network counts as followed**, because the text compares with `Some(false)`. -/
def Early.ctx (e : Early F) : ForYou.Context where
  follows := e.kind.in_network != some false
  reply := e.reply.isSome
  repost := e.repost.isSome

/-- `OONRetweetReplyFilter` keeps the post. `allow` is `EnablePhoenixOonReplies` and `rootOnly` is `PhoenixOonRepliesRootOnly`. -/
def Early.passes (allow rootOnly : Bool) (e : Early F) : Bool :=
  ForYou.passesKind e.ctx (!e.kind.ancestors.isEmpty) allow e.home rootOnly (e.kind.conversation_id.isSome && e.reply == e.kind.conversation_id)

/-- What a filter keeps and removes that looks at one post at a time. -/
def splits (p : Early F → Bool) (cs : List (Early F)) : List (Early F) × List (Early F) := (cs.filter p, cs.filter fun c => !p c)

theorem partition_early (fm : FloatModel F) (cs : List (Early F)) (p : Early F → Bool) (f : Fun F) (b : Bool) (s : Env F)
    (h : ∀ c ∈ cs, f [c.enc] s = .ok (.bool (p c)) s) : partitionFn fm [.val (.list (cs.map Early.enc)), .fn b f] s = .ok (filterV (splits p cs)) s :=
  partition_state fm _ f b s s _ _ (by simp [Early.enc, isRef]) (splitF_eq f _ p s cs h)

/-- The two switches are in the feature table, with their type. -/
structure Replies (ps : List (String × Val F)) (allow rootOnly : Bool) : Prop where
  allow_ : assoc "EnablePhoenixOonReplies" ps = some (.bool allow)
  root_ : assoc "PhoenixOonRepliesRootOnly" ps = some (.bool rootOnly)

/-- **The parsed `OONRetweetReplyFilter::filter`**, for any posts and both switches. -/
theorem oon_run (fm : FloatModel F) {fs ps : List (String × Val F)} {allow rootOnly : Bool} (hp : assoc "params" fs = some (.struct "Params" ps))
    (r : Replies ps allow rootOnly) (cs : List (Early F)) (s : Env F) :
    oonFn fm [.val me, .val (queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (splits (Early.passes allow rootOnly) cs)) s := by
  simp [oonFn, Bridge.Src.oonRetweetReplyFilter, rust, me, hp, r.allow_, r.root_]
  rw [partition_early fm cs (Early.passes allow rootOnly)]
  · simp [rust]
  · intro c _
    simp [rust, Early.passes, ForYou.passesKind, Early.ctx]
    grind

theorem query_params (q : AttachProof.Query F) : assoc "params" (queryFields q) = some (.struct "Params" q.req.base.params) := AttachProof.q_params q
end EarlySelectionProof
