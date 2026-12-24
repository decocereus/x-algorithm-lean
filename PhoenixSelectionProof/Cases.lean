import LateSelectionProof.Holds
import PhoenixSelectionProof.Request

/-!
Made-up requests for the whole pipeline.

Each has one source, no early hydrator, none of the five scorers on, and one late hydrator, which writes the visibility action of each post. All 22 early filters are on. Which of the late filters
are on is what their parsed `enable` says. The posts come with their scores. The posts and every answer of a service are written down here. Nothing says that a real request can look like this.
-/
namespace PhoenixSelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History)
open WiringProof (Built phoenix)
open EarlySelectionProof (Wrap Kind)
open LateSelectionProof (lateFilter)
open LateSelectionProof.Examples (V idOf blank meters upTo hidden)

/-! ## The posts -/

/-- A post as the hydrators leave it, and what the visibility service will say about it. -/
structure Row where
  id : Nat
  score : Option Float := none
  repost : Option Nat := none
  author : Nat := 1
  /-- `in_network` -/
  network : Option Bool := none
  /-- The visibility service answers `Action::Drop`. -/
  hide : Bool := false

/-- The fields that the early filters read, and those that the late hydrators write to, empty. -/
def Row.rest (r : Row) : List (String × V) :=
  ("conversation_id", .none) :: ("in_network", optV boolV r.network) :: ("served_type", .none) :: ("ancestors", .list []) :: blank
def Row.whole (r : Row) : Whole Float where
  post := { post := { tweet_id := r.id, author_id := r.author, retweeted_tweet_id := r.repost, rest := r.rest }
            score := r.score
            marks := { scores := {} } }
  rest_ok := by simp [Row.rest, blank]
def Row.kind (r : Row) : Kind := { in_network := r.network }
/-- What `LateSelectionProof.Examples` keeps of it: the visibility hydrator of that file goes by the id. -/
def Row.late (r : Row) : LateSelectionProof.Examples.Row :=
  { id := r.id, score := r.score, repost := r.repost, action := if r.hide then some "Action::Drop" else none }

/-! ## The request -/

structure Case where
  rows : List Row
  /-- The world of `AuthorSocialgraphFilter` rejects the posts of these authors. -/
  muted : List Int := []

/-- The request of `LateSelectionProof.Examples` with the published values of the switches. -/
def Case.late (c : Case) : LateSelectionProof.Examples.Case := { rows := c.rows.map Row.late, extras := 30 }
abbrev Case.outer (c : Case) : Outer Float := c.late.outer
/-- The same query, with the two switches of `OONRetweetReplyFilter` at their published `false`. -/
def Case.query (c : Case) : AttachProof.Query Float :=
  let q := c.late.query
  { q with req := { q.req with base := { q.req.base with
    params := ("EnablePhoenixOonReplies", .bool false) :: ("PhoenixOonRepliesRootOnly", .bool false) :: q.req.base.params } } }

section
variable (c : Case)

/-- The author of the post is muted. -/
def Case.mutes (v : V) : Bool := match fieldV "author_id" v with | some (.int _ n) => c.muted.contains n | _ => false
/-- **The answers for the 19 filters that are read as partitions.** No statement panics, each condition is false, and each question about a post is answered with yes, except that
`AuthorSocialgraphFilter` rejects the posts of muted authors. -/
def world : PartitionFilterProof.Worlds Float := fun k _ _ _ _ => ⟨false, fun _ v => !(k.type == "AuthorSocialgraphFilter" && c.mutes v), none⟩

/-- What is on besides the scorers and the late filters. -/
def running : List String := earlyNames ++ ["ThunderSource", "TopKScoreSelector", "VFCandidateHydrator"]
/-- The scorers and the late filters ask their parsed `enable`. Of the others these are on, and no other. For the 19 filters this is an answer that is written down, and not their `enable`. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => b | _ => false)
  | none => match lateFilter c.outer.fm c.late.picker k.type with
    | some f => (match f.on [.val me, .val q.enc] [] with | .ok (.bool b) _ => b | _ => false)
    | none => running.contains k.type

/-- All other components. No filter in the constructor's lists is left to this one. -/
def others : Components Float where
  hydrateQuery q := pure q
  hydrateDependentQuery q := pure q
  fetchCandidates _ := pure []
  hydrate _ cs := pure cs
  hydratePost _ cs := pure cs
  retain _ := pure false
  resultSize _ := pure 0
  finalize _ cs := pure cs
  filters := pure []
  postFilters := pure []
  scorers := pure []
  selector := pure phoenix.selector
  effects := pure []
  filterOn k q := pure (on c k q)
  filterRun _ _ _ _ := StageProof.stuck
  scorerOn k q := pure (on c k q)
  scorerRun _ _ _ := StageProof.stuck
  scorerApply _ _ _ := StageProof.stuck
  selectorOn k q := pure (on c k q)
  selectorRun _ _ _ := StageProof.stuck
  effectOn _ _ := pure false
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

def passing (_ : Built) (_ : History Float) : Wrap := .passes
/-- **The components of the theorem**: the five scorers, the selector and all 27 filters are their texts. -/
def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (stack c.outer.fm passing passing (world c) c.late.picker (fun _ => meters) (others c))
def fetches : StageProof.Fetches (AttachProof.Query Float) V Built where
  sources := pure []
  sourceOn k q := pure (on c k q)
  join vs := pure (vs.map fun _ => some ((c.rows.map Row.whole).map Whole.enc))
def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on c k, hydrate := fun q => some (.ok q), update := fun q _ => q }
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) V :=
  .one { enable := on c k, hydrate := fun _ cs => some (cs.map .ok), update := fun v _ => if k.type = "VFCandidateHydrator" then c.late.verdict v else v }
abbrev crew := phoenix.crew (query c) (part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

/-- The parsed `execute_stages` on the request of the case. -/
def ran_ := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []
/-- The posts that the response has, and those that the 27 filters removed. -/
def through : Option (List Nat × List Nat) := match ran_ c with
  | .ok (.struct _ fs, _) _ => match assoc "selected_candidates" fs, assoc "filtered_candidates" fs with
    | some (.cands a), some (.cands b) => some (a.map idOf, b.map idOf)
    | _, _ => none
  | _ => none
end

/-! ## Two requests -/

/-- **Copies, and a better score that does not help.** 2 and 30 repost 900, and 1 is there twice. 5 is a repost from outside the network. The author of 6 is muted. The visibility service drops 4. By
score the order is 30, 5, 6, 1, 2, 4. -/
def copies : Case where
  muted := [7]
  rows := [{ id := 2, repost := some 900, score := some 3 }, { id := 1, score := some 5 }, { id := 30, repost := some 900, score := some 9 }, { id := 1, score := some 5 },
    { id := 5, repost := some 800, network := some false, score := some 8 }, { id := 6, author := 7, score := some 7 }, { id := 4, score := some 1, hide := true }]

/-- Two neighbours change places. -/
def swapped : List Row → List Row
  | a :: b :: l => b :: a :: swapped l
  | l => l
/-- **51 posts with 51 ids and 51 originals.** 1 has the best score, then 2, and so on. In memory they are not in that order. The visibility service drops 2, 4, …, 38. These are the ids, scores and
visibility answers of `LateSelectionProof.Examples.distinct51`, which starts at the selection. -/
def distinct : Case where
  rows := swapped ((List.range 51).map fun n => { id := n + 1, score := some (100 - (n + 1).toFloat), hide := hidden.contains (n + 1) })
end PhoenixSelectionProof.Examples
