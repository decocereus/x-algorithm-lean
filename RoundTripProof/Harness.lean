import RoundTripProof.Edited
import RoundTripProof.Configured
import RequestPathProof.Examples
import OutcomeProof.Examples

/-!
The harness for small runs of the whole loop, on 64-bit floats: `Examples.lean` and `Edits.lean`. The kernel runs the parsed stage of the home mixer, its parsed request, the parsed service with the parsed `rank`, and the
merge. The cold start is off, because its sort does not run in the kernel. `copy_round` has it for every request.

The posts are made up. A repost has an id of its own and beside it the id of the post that it repeats.
-/
namespace RoundTripProof.Examples
open Bridge
open Bridge.Machine (f64)
open ForYou.Scoring (Post')
open ReplyPathProof
open RequestPathProof (whole asking cachedAsk named Marks Flags rowCtx buildCtx shapeFn)
open LocalValueProof.Witness (pow)
open OutcomeProof.Examples (Seen seen float)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev V := Val Float
abbrev fm : FloatModel Float := f64 pow

/-- An ordinary post and a repost of it, each with a cached weighted score. That is their local score here. -/
def post (i : Nat) (w : Float) : Post' Float := { tweet_id := i, author_id := i + 10, weighted_score := some w }
def repost (i source : Nat) (w : Float) : Post' Float := { post i w with retweeted := some source }

/-- What the service does with the scores after the value model, and whether it has a config. The value model gives nothing here, so the sent scores are served. -/
def server (config : Bool := false) (dedup : List (Option Float) → ScoringInputs.Ans (List (Option Float)) := .ok) (down : Option V := none) : Site Float where
  down := down
  outside := {
    compute := fun _ => .ok (.none, [none, none, none, none, none]), resolve := fun _ => ScoringInputs.publishedTable fm, anonymous := ScoringInputs.publishedTable fm
    demote := .ok, dedup := dedup, critic := .ok, diversify := fun _ _ _ => .stuck "DPP", history := fun _ => [], codes := fun _ => [], dropped := false }
  around := { permit := true, coin := false, user := none, user_alt := none, changed_at := 0, sorts := fun _ => .ok }
  server := ⟨none, false, config⟩

/-- The posts, and the server that they meet. -/
structure Case where
  posts : List (Post' Float)
  site : Site Float := server

/-- The two texts that the edits change. `none` is the published one. -/
structure Texts where
  ask : Option Rs := none
  answer : Option Rs := none

namespace Case
def cands (c : Case) : List (OutcomeProof.Cand Float) := c.posts.map fun p => whole p {} false {}
/-- A request with cached scores and the published switches, without the cold start. -/
def query : OutcomeProof.Req Float :=
  let q := asking {} ⟨9, 1000, true, false, [], false, false, "RequestType::ForYou", none, [], none⟩
  { q with base := { q.base with params := ("EnableViewerColdStart", .bool false) :: q.base.params } }
/-- The parsed `rank`, with another text for the rows of the reply if given. -/
def rank (c : Case) (x : Texts) : ScoringInputs.Fn Float := match x.answer with
  | none => rankFn fm c.site.outside
  | some text =>
    let G := rankCtx fm c.site.outside
    callFn { G with fns := G.fns.map fun (n, f) => if n = "ranked_candidates" then (n, callFn { fm, dflt := some (.list []) } "Self" text) else (n, f) } "Self" Src.rank
/-- The parsed `build`, with another text for a row of the request if given. -/
def buildOf (x : Texts) := match x.ask with
  | none => RequestPathProof.buildFn fm (named : RequestPathProof.Elsewhere Float)
  | some text =>
    let G := buildCtx fm (named : RequestPathProof.Elsewhere Float)
    Bridge.callFn { G with meths := G.meths.map fun (n, k, f) => if n = "candidate" then (n, false, Bridge.callFn (rowCtx fm named) "RequestShape" text) else (n, k, f) } "RequestShape"
      RequestPathProof.Src.build
/-- `Site.reach` around this `rank`. -/
def reach (c : Case) (x : Texts) : List V → Except V (List (OutcomeProof.Row Float))
  | [_, _, Q] => match c.site.down with
    | some e => .error e
    | none => heard (handlerFn fm c.site.around (c.rank x) [serviceV c.site.server c.site.around, .ctor "Request" [carried Q]])
  | _ => .error (.str "arguments")
/-- `RequestPathProof.buildText` around this `build`, with no marks. -/
def build (x : Texts) (vs : List V) : OutcomeProof.Reply V := match vs with
  | [_, q, .list cs, .list ns, .list ts, .list ls] => match shapeFn fm [.val q] [] with
    | .ok h _ => match buildOf x [.val h, .val q, .val (.list cs), .val (.list ns), .val (.list ts), .val (.list (RequestPathProof.marked (fun _ => {}) ls 0))] [] with
      | .ok r _ => .gave r
      | _ => .silent
    | _ => .silent
  | _ => .silent
def world (c : Case) (x : Texts) : OutcomeProof.Outside Float :=
  let O := LocalValueProof.withText fm { LocalValueProof.Witness.outside with dns := fun vs _ => .gave (c.reach x vs), xds := fun vs _ => .gave (c.reach x vs) }
  { O with shape := RequestPathProof.shapeText fm, union := RequestPathProof.unionText fm, build := fun vs _ => build x vs }

/-- What can be seen of a run. -/
structure Shown where
  how : OutcomeProof.Examples.End
  /-- The posts after the stage: id, score and weighted score. -/
  posts : List Seen
  /-- The rows of the request: id, id of the original, and score. -/
  asked : List (Nat × Nat × Option UInt64)
  /-- The rows of the reply: id and score. -/
  answered : List (Nat × UInt64)
  /-- The fallbacks that `score` records. -/
  fallback : List String
  deriving DecidableEq

def rowsOf : V → List V
  | .struct _ fs => match assoc "candidates" fs with | some (.list l) => l | _ => []
  | _ => []
def natAt (n : String) (v : V) : Nat := match ColdProof.fieldOf n v with | some (.int _ i) => i.toNat | _ => 0
def shown (c : Case) (x : Texts) (r : OutcomeProof.Out Float V) : Shown :=
  let s := OutcomeProof.Examples.summary r
  let calls := match r with | .ok _ h | .panic h | .never h => h.calls | .stuck _ => []
  let sent := calls.filterMap fun e => if e.name = "rank" then e.args.getLast? else none
  { how := s.how, posts := s.posts
    asked := sent.flatMap fun Q => (rowsOf Q).map fun v => (natAt "tweet_id" v, natAt "retweeted_tweet_id" v, float (ColdProof.fieldOf "score" v))
    answered := sent.flatMap fun Q => match c.reach x [.unit, .unit, Q] with | .ok rs => rs.map fun r => (r.id, r.score.toBits) | .error _ => []
    fallback := s.calls.filterMap fun e => if e.1 = "record_fallback" then some e.2 else none }

/-- The run, with other texts if given. -/
def run (c : Case) (x : Texts := {}) : Shown :=
  shown c x (RankerOutcome.stage (c.world x) ⟨false, false⟩ query c.cands (.str "Scorer") {})

theorem reach_is (c : Case) : c.reach {} = c.site.reach fm := by
  have h : c.rank {} = rankFn fm c.site.outside := rfl
  funext vs; unfold reach Site.reach Site.serve; rw [h]
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all
theorem build_is (vs : List V) (past : List (OutcomeProof.Event Float)) : build {} vs = RequestPathProof.buildText fm named (fun _ _ _ => {}) vs past := by
  have h : buildOf {} = RequestPathProof.buildFn fm (named : RequestPathProof.Elsewhere Float) := rfl
  unfold build RequestPathProof.buildText; rw [h]
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all
/-- With no edit it is the loop of the theorems. -/
theorem world_is (c : Case) : c.world {} = World fm (fun _ _ => c.site) LocalValueProof.Witness.outside named (fun _ _ _ => {}) := by
  have h : build {} = fun vs => RequestPathProof.buildText fm named (fun _ _ _ => {}) vs [] := funext fun vs => build_is vs []
  unfold world; rw [reach_is, h]; rfl
end Case

end RoundTripProof.Examples
