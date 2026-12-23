import OutcomeProof.Model
import ColdStartSelection

/-!
Requests on which the kernel runs the parsed texts, with 64-bit floats. The answers of the services are made up. They show that each case
of the theorems occurs, and which values pass. They do not say what the real ranker answers. The cold start is off, because its sort does
not run in the kernel. `RankerOutcome.score_source` has it for every request.
-/
namespace OutcomeProof.Examples
open Bridge (Val assoc)

abbrev V := Val Float

/-- A request: its posts, what was attached and cached, the switches and what the services answer. -/
structure Case where
  posts : List (Cand Float)
  built : Built := ⟨false, false⟩
  hasCached : Bool := false
  blob : Option (List V) := none
  critic : Bool := false
  fallback : Bool := false
  eta : Float := 0
  multiplicative : Bool := false
  xds : Reply (Except V (List (Row Float))) := .gave (.ok [])
  dns : Reply (Except V (List (Row Float))) := .gave (.ok [])
  phoenix : Reply (Except V (Option (VmReply Float))) := .gave (.ok none)
  /-- What the bytes of a cached answer mean. -/
  decoded : Option (List (Row Float)) := none

def cold : ColdProof.World Float := ColdStartSelection.calm ColdStartSelection.hour ColdStartSelection.mean
def aged (i : Nat) (w : Option Float := none) : Cand Float := { post := ColdStartSelection.big i, weighted := w }

/-- The value model gives every post 7. -/
def Case.outside (c : Case) : Outside Float where
  cold := cold
  blank := { post := { tweet_id := 0, author_id := 0 } }
  multiplicative _ := c.multiplicative
  value _ _ := 7
  shape _ := ⟨false, false, false⟩
  union a _ := a
  decode _ := c.decoded
  overridden _ := false
  helper g _ := .str g
  topics _ _ := .gave []
  labels _ _ := .gave []
  build _ _ := .gave (.str "request")
  recent _ _ := .gave true
  gate _ _ := .gave true
  xds _ _ := c.xds
  dns _ _ := c.dns
  phoenix _ _ := c.phoenix

def Case.query (c : Case) : Req Float where
  base := { params := ("EnableViewerColdStart", .bool false) :: ColdStartSelection.defaults cold ++ [("EnableRankerVmRank", .bool c.critic), ("EnableCachedCritic", .bool c.critic),
    ("VMRankerEnableFallback", .bool c.fallback), ("PageDecodeEta", .flt c.eta), ("PageDecodePriorTau", .flt 0.2), ("VMRankerClusterId", .str "Experiment1"),
    ("PhoenixExperimentOverrides", .str "")] }
  hasCached := c.hasCached
  blob := c.blob

/-- The id, the score and the weighted score of a post, as bits. -/
abbrev Seen := Nat × Option UInt64 × Option UInt64
def seen (i : Nat) (s w : Float) : Seen := (i, some s.toBits, some w.toBits)
def float : Option V → Option UInt64
  | some (.some (.flt x)) => some x.toBits
  | _ => none
def look (v : V) : Seen := (match fieldOf "tweet_id" v with | some (.int _ n) => n.toNat | _ => 0, float (fieldOf "score" v), float (fieldOf "weighted_score" v))

inductive End | returned | panicked | silent | stuck
  deriving DecidableEq

/-- How the stage ended, the posts after it, and the calls that left with their first text argument. -/
structure Shown where
  how : End
  posts : List Seen
  calls : List (String × String)
  deriving DecidableEq

def summary : Out Float V → Shown
  | .ok (.list vs) h => ⟨.returned, vs.map look, calls h⟩
  | .ok _ _ | .stuck _ => ⟨.stuck, [], []⟩
  | .panic h => ⟨.panicked, [], calls h⟩
  | .never h => ⟨.silent, [], calls h⟩
where
  calls (h : Past Float) := (h.calls.filter fun e => ["rank", "predict", "record_ranker_vm_rank", "record_fallback"].contains e.name).map fun e =>
    (e.name, match e.args with | .str s :: _ | .ctor _ [.str s] :: _ => s | _ => "")

/-- The whole stage with other texts for `score`, for `update` and for the functions that `score` calls. -/
def Case.with (c : Case) (score update : Bridge.Rs) (fns : List (String × Fn Float) := []) : Shown :=
  let O := c.outside
  summary (stageFn O (callFn (OutcomeProof.base O (fns ++ linked O)) score) (updateFn O update) c.built.enc c.query.enc (.str "Scorer") (c.posts.map Cand.enc) {})

/-- The published texts. -/
def Case.run (c : Case) : Shown := c.with Src.score Src.update

/-! ## A reply -/

/-- Two posts with id 2, one with id 9 that the reply does not have, a row for 7 that nobody asked about, and two rows for 1. -/
def uneven : Case where
  posts := [aged 1, aged 2, aged 2, aged 9]
  dns := .gave (.ok [⟨1, 3, none, []⟩, ⟨2, 5, some 6, []⟩, ⟨7, 8, none, []⟩, ⟨1, 4, none, []⟩])

/-- Four posts come back in order. Post 1 has its last row, the second 2 and the 9 have the local score. -/
theorem uneven_run : uneven.run = ⟨.returned, [seen 1 4 7, seen 2 5 6, seen 2 7 7, seen 9 7 7], [("rank", "dns"), ("record_fallback", "missing_candidate")]⟩ := by
  decide +kernel

/-- An empty reply. -/
theorem empty_run : ({ posts := [aged 1, aged 2] } : Case).run =
    ⟨.returned, [seen 1 7 7, seen 2 7 7], [("rank", "dns"), ("record_fallback", "missing_candidate")]⟩ := by decide +kernel

/-- No posts. -/
theorem nobody_run : ({ posts := [] } : Case).run = ⟨.returned, [], [("rank", "dns")]⟩ := by decide +kernel

/-- **Any number passes**: a zero, a negative number, infinity and NaN. -/
theorem odd_run : ({ posts := [aged 1, aged 2, aged 3, aged 4], dns := .gave (.ok [⟨1, 0, some 0, []⟩, ⟨2, -1, none, []⟩, ⟨3, 1/0, none, []⟩, ⟨4, 0/0, none, []⟩]) } : Case).run =
    ⟨.returned, [seen 1 0 0, seen 2 (-1) 7, seen 3 (1/0) 7, seen 4 (0/0) 7], [("rank", "dns")]⟩ := by decide +kernel

/-! ## Failure -/

def down : Reply (Except V (List (Row Float))) := .gave (.error (.str "down"))

theorem failed_run : ({ posts := [aged 1, aged 2 (some 4)], dns := down } : Case).run =
    ⟨.returned, [seen 1 7 7, seen 2 4 4], [("rank", "dns"), ("record_fallback", "rpc_error")]⟩ := by decide +kernel

/-- xDS fails. At the default DNS is not tried, although it would have answered. -/
def viaXds : Case where
  posts := [aged 1]
  built := ⟨true, false⟩
  xds := down
  dns := .gave (.ok [⟨1, 3, none, []⟩])
theorem xds_run : viaXds.run = ⟨.returned, [seen 1 7 7], [("rank", "xds"), ("record_fallback", "rpc_error")]⟩ := by decide +kernel
theorem second_try_run : ({ viaXds with fallback := true } : Case).run = ⟨.returned, [seen 1 3 7], [("rank", "xds"), ("rank", "dns")]⟩ := by decide +kernel

/-- **The ranker never answers.** The stage does not end. -/
theorem silent_run : ({ posts := [aged 1], dns := .silent } : Case).run = ⟨.silent, [], [("rank", "dns")]⟩ := by decide +kernel

/-! ## Cached scores and the cached critic -/

/-- A cached score of 4 stays in additive mode and is computed again in multiplicative mode. -/
theorem cached_run : ({ posts := [aged 1 (some 4)], dns := down } : Case).run.posts = [seen 1 4 4] ∧
    ({ posts := [aged 1 (some 4)], dns := down, multiplicative := true } : Case).run.posts = [seen 1 7 7] := by decide +kernel

/-- A cached request that wants the critic. The ranker would say 3 and the critic 9. -/
def critical : Case where
  posts := [aged 1 (some 4), aged 2 (some 5)]
  built := ⟨false, true⟩
  hasCached := true
  blob := some [.bool true]
  critic := true
  eta := 1
  dns := .gave (.ok [⟨1, 3, none, []⟩, ⟨2, 3, none, []⟩])
  phoenix := .gave (.ok (some ⟨"", [.bool true]⟩))
  decoded := some [⟨1, 9, none, []⟩]

/-- The critic is used, and the ranker is not asked, not even for the post that the critic left out. -/
theorem critic_run : critical.run = ⟨.returned, [seen 1 9 4, seen 2 5 5], [("record_ranker_vm_rank", "cached_sent"), ("predict", "phoenix"),
    ("record_ranker_vm_rank", "cached_used"), ("record_fallback", "missing_candidate")]⟩ := by decide +kernel

/-- The answers of Phoenix that are no use, what the bytes mean, and the reason that is counted. -/
def useless : List (Reply (Except V (Option (VmReply Float))) × Option (List (Row Float)) × String) := [
  (.gave (.error (.str "down")), some [⟨1, 9, none, []⟩], "cached_rpc_error"), (.gave (.ok none), some [⟨1, 9, none, []⟩], "cached_missing"),
  (.gave (.ok (some ⟨"bad", [.bool true]⟩)), some [⟨1, 9, none, []⟩], "cached_error"), (.gave (.ok (some ⟨"", []⟩)), some [⟨1, 9, none, []⟩], "cached_error"),
  (.gave (.ok (some ⟨"", [.bool true]⟩)), none, "cached_decode_error")]

/-- The ranker answers each time. -/
theorem critic_miss_run : (useless.map fun x => ({ critical with phoenix := x.1, decoded := x.2.1 } : Case).run) = (useless.map fun x : _ × _ × String =>
    (⟨.returned, [seen 1 3 4, seen 2 3 5], [("record_ranker_vm_rank", "cached_sent"), ("predict", "phoenix"), ("record_ranker_vm_rank", x.2.2), ("rank", "dns")]⟩ : Shown)) := by
  decide +kernel

/-- The cached blob is empty. -/
theorem critic_empty_run : ({ critical with blob := some [] } : Case).run = ⟨.returned, [seen 1 3 4, seen 2 3 5], [("record_ranker_vm_rank", "cached_blob_miss"), ("rank", "dns")]⟩ := by decide +kernel

/-- A reply is already attached to the first post. Nobody is asked. -/
theorem attached_run : ({ posts := [{ aged 1 with attached := some [⟨1, 3, none, []⟩, ⟨2, 2, none, []⟩] }, aged 2], dns := down } : Case).run =
    ⟨.returned, [seen 1 3 7, seen 2 2 7], [("record_ranker_vm_rank", "used")]⟩ := by decide +kernel
end OutcomeProof.Examples
