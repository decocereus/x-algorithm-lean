import OutcomeProof.Semantics
import ColdProof.Model

/-!
What `VMRanker::score` computes, written out, how its inputs are encoded, and what it asks from outside.

Nothing here is assumed about the text. `OutcomeProof/Score.lean` proves that running the text gives `scoreM`.
-/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc)
variable {F : Type}

/-! ## Data -/

/-- `RankedCandidate`: one row of a reply. `heads` are `head`, `contribution` and `share`. -/
structure Row (F : Type) where
  id : Nat
  score : F
  weighted : Option F := none
  heads : List (Val F × Val F × Val F) := []

def Row.enc (r : Row F) : Val F := .struct "RankedCandidate" [("tweet_id", u64 r.id), ("score", .flt r.score),
  ("weighted_score", optV .flt r.weighted), ("top_heads", .list (r.heads.map fun x =>
    .struct "HeadContribution" [("head", x.1), ("contribution", x.2.1), ("share", x.2.2)]))]

/-- `RankResponse` -/
def respV (rows : List (Row F)) : Val F := .struct "RankResponse" [("candidates", .list (rows.map Row.enc))]

/-- `PostCandidate`: the fields that `author_cold_start.rs` reads, those that `vm_ranker.rs` reads or writes, and all others
in `post.rest`. -/
structure Cand (F : Type) where
  post : ColdProof.Post F
  weighted : Option F := none
  score : Option F := none
  lift : Option Nat := none
  negative : Bool := false
  quality : Val F := .tup []
  slate : Option (Val F) := none
  served : Option (Val F) := none
  /-- `top_heads` -/
  heads : List (Val F) := []
  /-- The reply that `PhoenixScorer` attached: `ranker_vm_rank`. -/
  attached : Option (List (Row F)) := none

abbrev Cand.id (c : Cand F) : Nat := c.post.tweet_id

def Cand.fields (c : Cand F) : List (String × Val F) := [
  ("weighted_score", optV .flt c.weighted), ("score", optV .flt c.score),
  ("cold_start_lift_to_rank", optV (fun n : Nat => .int .u32 (n : Int)) c.lift), ("negative_sentiment", .bool c.negative),
  ("video_quality", c.quality), ("slate_context", optV _root_.id c.slate), ("served_slate_context", optV _root_.id c.served),
  ("top_heads", .list c.heads), ("ranker_vm_rank", optV (fun rows => .struct "RankerVmRank" [("response", respV rows)]) c.attached)]

/-- The candidate as `ColdProof` sees it. -/
def Cand.full (c : Cand F) : ColdProof.Post F := { c.post with rest := c.fields ++ c.post.rest }
def Cand.enc (c : Cand F) : Val F := c.full.enc

/-- `ScoredPostsQuery`: the fields that the texts read. -/
structure Req (F : Type) where
  base : ColdProof.Query F
  hasCached : Bool := false
  rescore : Bool := false
  /-- `cached_critic_blob`, as bytes. -/
  blob : Option (List (Val F)) := none
  columnar : Option (Val F) := none
  requestId : Val F := .tup []
  app : Val F := .tup []

def Req.full (q : Req F) : ColdProof.Query F := { q.base with rest := [
  ("has_cached_posts", .bool q.hasCached), ("rescore_cached_posts", .bool q.rescore),
  ("cached_critic_blob", optV .list q.blob), ("columnar_scoring_sequence", optV id q.columnar),
  ("request_id", q.requestId), ("client_app_id", q.app)] ++ q.base.rest }
def Req.enc (q : Req F) : Val F := q.full.enc

/-- `reuses_cached_scores` -/
def Req.reuses (q : Req F) : Bool := q.hasCached && !q.rescore

/-- The switches that these texts read. -/
structure Knobs (F : Type) where
  rankerVmRank : Bool
  cachedCritic : Bool
  fallback : Bool
  eta : F
  tau : F
  cluster : Val F
  overrides : Val F

structure Reads (tbl : List (String × Val F)) (k : Knobs F) : Prop where
  rankerVmRank : assoc "EnableRankerVmRank" tbl = some (.bool k.rankerVmRank)
  cachedCritic : assoc "EnableCachedCritic" tbl = some (.bool k.cachedCritic)
  fallback : assoc "VMRankerEnableFallback" tbl = some (.bool k.fallback)
  eta : assoc "PageDecodeEta" tbl = some (.flt k.eta)
  tau : assoc "PageDecodePriorTau" tbl = some (.flt k.tau)
  cluster : assoc "VMRankerClusterId" tbl = some k.cluster
  overrides : assoc "PhoenixExperimentOverrides" tbl = some k.overrides

/-- `VMRanker`: whether it was built with an xDS client and with a Phoenix client. -/
structure Built where
  xds : Bool
  phoenix : Bool

def client (s : String) : Val F := .ctor "client" [.str s]
def Built.enc (b : Built) : Val F := .struct "VMRanker" [("client", client "dns"),
  ("xds_client", if b.xds then .some (client "xds") else .none),
  ("phoenix_dispatch", if b.phoenix then .some (client "phoenix") else .none), ("author_cold_start", ColdProof.scorer)]

/-- The three fields of `RequestShape` that `score` asks about. -/
structure Shape where
  topics : Bool
  history : Bool
  labels : Bool

def Shape.enc (s : Shape) : Val F := .struct "RequestShape" [("post_topics", .bool s.topics), ("dpp_history", .bool s.history),
  ("engagement_ineligible", .bool s.labels)]

/-- `PostLabels`, as far as `score` reads it. -/
structure Label (F : Type) where
  negative : Bool
  quality : Val F

def Label.enc (l : Label F) : Val F := .struct "PostLabels" [("negative_sentiment", .bool l.negative), ("video_quality", l.quality)]

/-- `VmRankResult`: an error text, which is empty if there is none, and the bytes of a `RankResponse`. -/
structure VmReply (F : Type) where
  error : String
  bytes : List (Val F)

/-! ## The outside -/

/-- **Everything that `score` gets from outside its texts.** Each field is any function. A field with `Reply` may also panic or
never come back, and may depend on its arguments and on all earlier calls. -/
structure Outside (F : Type) where
  /-- Numbers, the clock, the draws and the author rules of the cold start. -/
  cold : ColdProof.World F
  /-- `PostCandidate::default()` -/
  blank : Cand F
  /-- `value_model::weights_for(query).multiplicative` -/
  multiplicative : Val F → Bool
  /-- `value_model::weighted_score(query, weights_for(query), candidate)` -/
  value : Val F → Val F → F
  shape : Val F → Shape
  /-- `VideoQualityLabels::union` -/
  union : Val F → Val F → Val F
  /-- `RankResponse::decode` -/
  decode : List (Val F) → Option (List (Row F))
  /-- `overrides.contains_key("critic.debias")` -/
  overridden : List (Val F) → Bool
  /-- Functions whose results the texts only pass on. -/
  helper : String → List (Val F) → Val F
  topics : List (Val F) → List (Event F) → Reply (List (Val F))
  labels : List (Val F) → List (Event F) → Reply (List (Label F))
  /-- `RequestShape::build` -/
  build : List (Val F) → List (Event F) → Reply (Val F)
  recent : List (Val F) → List (Event F) → Reply Bool
  gate : List (Val F) → List (Event F) → Reply Bool
  xds : List (Val F) → List (Event F) → Reply (Except (Val F) (List (Row F)))
  dns : List (Val F) → List (Event F) → Reply (Except (Val F) (List (Row F)))
  phoenix : List (Val F) → List (Event F) → Reply (Except (Val F) (Option (VmReply F)))

def result {α : Type} (e : α → Val F) : Except (Val F) α → Val F
  | .ok a => okV (e a)
  | .error m => errV m

def vmV (o : Option (VmReply F)) : Val F := .struct "Predictions" [("vm", optV (fun r : VmReply F =>
  .struct "VmRankResult" [("error", .str r.error), ("rank_response", .list r.bytes)]) o)]

def helpers : List String := ["VMRankerCluster::parse", "gate_name", "host", "to_string", "encode_to_vec", "parse_experiment_overrides",
  "page_decode_params", "PhoenixScorer::resolve_cluster", "ComponentStats::begin", "name", "type_name_of_val", "finish_with_results"]
def metrics : List String := ["record_ranker_vm_rank", "record_request", "record_dpp_history_stale_cached", "record_fallback"]

def Outside.pures (O : Outside F) (g : String) (vs : List (Val F)) : Option (Val F) :=
  if g = "value_model::weights_for" then match vs with
    | [q] => some (.struct "ValueModelWeights" [("multiplicative", .bool (O.multiplicative q))])
    | _ => none
  else if g = "value_model::weighted_score" then match vs with
    | [q, _, c] => some (.flt (O.value q c))
    | _ => none
  else if g = "RequestShape::from_query" then match vs with | [q] => some (O.shape q).enc | _ => none
  else if g = "union" then match vs with | [a, b] => some (O.union a b) | _ => none
  else if g = "RankResponse::decode" then match vs with
    | [.list b] => some (match O.decode b with | some rows => okV (respV rows) | none => errV (.tup []))
    | _ => none
  else if g = "vm_rank_result" then match vs with | [.struct "Predictions" [(_, v)]] => some v | _ => none
  else if g = "contains_key" then some (.bool (O.overridden vs))
  else if helpers.contains g then some (O.helper g vs)
  else none

def Outside.ask (O : Outside F) (g : String) (vs : List (Val F)) : Option (List (Event F) → Reply (Val F)) :=
  if metrics.contains g then some fun _ => .gave (.tup [])
  else if g = "candidate_topics" then some fun p => (O.topics vs p).map .list
  else if g = "post_labels" then some fun p => (O.labels vs p).map fun l => .list (l.map Label.enc)
  else if g = "build" then some (O.build vs)
  else if g = "has_recent_served_response" then some fun p => (O.recent vs p).map .bool
  else if g = "xds::use_xds_for_vm_ranker_cluster" then some fun p => (O.gate vs p).map .bool
  else if g = "rank" then match vs with
    | .ctor "client" [.str c] :: _ => if c = "xds" then some fun p => (O.xds vs p).map (result respV)
      else if c = "dns" then some fun p => (O.dns vs p).map (result respV) else none
    | _ => none
  else if g = "predict" then some fun p => (O.phoenix vs p).map (result vmV)
  else none

/-! ## Linking -/

/-- A function of `ColdProof`, which counts clock readings and draws. -/
def lift (f : ColdProof.Fn F) : Fn F := fun vs h => match f vs h.tick with
  | .ok v t => .ok v { h with tick := t }
  | .panic => .panic h
  | .stuck w => .stuck w

section
variable (O : Outside F)

def base (fns : List (String × Fn F)) : World F :=
  { fm := O.cold.fm, blank := O.blank.enc, fns, pures := O.pures, ask := O.ask }

def reusesFn : Fn F := callFn (base O []) Src.reuses
def slatesFn : Fn F := callFn (base O [("reuses_cached_scores", reusesFn O)]) Src.slates
/-- `local_scores`, with the parsed cold start of `ColdProof`. -/
def localFn : Fn F := callFn (base O [("apply_with_decisions", lift (ColdProof.coldStartFn O.cold))]) Src.localScores
def rankFn : Fn F := callFn (base O []) Src.rank
def criticFn : Fn F := callFn (base O []) Src.critic

def linked : List (String × Fn F) := [
  ("local_scores", localFn O), ("slate_contexts", slatesFn O), ("reuses_cached_scores", reusesFn O),
  ("lift_to_rank", lift (ColdProof.liftToRankFn O.cold)), ("sends_post_topics", callFn (base O []) Src.sendsTopics),
  ("sends_dpp_history", callFn (base O []) Src.sendsHistory), ("sends_engagement_ineligible", callFn (base O []) Src.sendsLabels),
  ("rank", rankFn O), ("rank_with_cached_critic", criticFn O)]

/-- **The parsed `VMRanker::score`**, calling the parsed functions above. -/
def scoreFn : Fn F := callFn (base O (linked O)) Src.score
end

/-! ## The stage around `score` -/

section
variable (O : Outside F)

/-- The parsed `Scorer::run` with the `score` of some scorer. -/
def runFn (score : Fn F) : Fn F := callFn (base O [("score", score)]) Src.scorerRun
/-- What a parsed `update` leaves in the candidate. -/
def updateFn (text : Rs) : Fn F := leaves (base O []) text "candidate"
/-- What the parsed `update_all` leaves in the list. -/
def updateAllFn (update : Fn F) : Fn F := leaves (base O [("update", update)]) Src.updateAll "candidates"

/-- `Scorer::run` and then `update_all`, as the parsed `score` stage of `StageRunner` calls them. -/
def stageFn (score update : Fn F) (self query stage : Val F) (cs : List (Val F)) : M F (Val F) := do
  let rs ← runFn O score [self, query, .list cs, stage]
  updateAllFn O update [self, .list cs, rs]
end

/-! ## What they compute -/

section
variable (O : Outside F)

/-- The local weighted score: the cached one in additive mode if there is one, otherwise that of the value model. -/
def weigh (q : Req F) (c : Cand F) : F :=
  match c.weighted with
  | some x => if O.multiplicative q.enc then O.value q.enc c.enc else x
  | none => O.value q.enc c.enc

/-- `slate_contexts` -/
def slates (q : Req F) (cs : List (Cand F)) : Option (List (Val F)) :=
  (cs.mapM fun c : Cand F => c.served).or (if q.reuses then cs.mapM fun c : Cand F => c.slate else none)

/-- The lift that the cold start recorded for post `i`. -/
def liftOf (o : ColdProof.Outcome F) (i : Nat) : Option Nat := o.lift.bind fun l => if l.1 = i then some l.2 else none

/-- What `score` has for post `i` before it asks anyone. -/
def localOne (q : Req F) (cs : List (Cand F)) (o : ColdProof.Outcome F) (i : Nat) (c : Cand F) : Cand F :=
  { O.blank with
    weighted := some (weigh O q c), score := o.scores[i]?, lift := liftOf o i, negative := c.negative, quality := c.quality
    slate := (slates q cs).bind (·[i]?) }
def locals (q : Req F) (cs : List (Cand F)) (o : ColdProof.Outcome F) : List (Cand F) := cs.mapIdx fun i c => localOne O q cs o i c

/-- `scored.iter_mut().zip(&labels)` -/
def labelled : List (Cand F) → List (Label F) → List (Cand F)
  | c :: cs, l :: ls => { c with negative := c.negative || l.negative, quality := O.union c.quality l.quality } :: labelled cs ls
  | cs, _ => cs
end

/-- The row that a map keeps for this id: the last one. -/
def lastRow (rows : List (Row F)) (id : Nat) : Option (Row F) := rows.reverse.find? (·.id = id)

/-- One row, written into a post. -/
def Cand.take (c : Cand F) (r : Row F) : Cand F :=
  { c with score := some r.score, weighted := r.weighted.or c.weighted, heads := r.heads.map fun x => .tup [x.1, x.2.1, x.2.2] }

/-- The loop over the reply. `seen` are the ids that were looked up before: `remove` finds nothing for them. The number counts
the posts without a row. -/
def merge (rows : List (Row F)) : List Nat → List (Nat × Cand F) → List (Cand F) × Nat
  | _, [] => ([], 0)
  | seen, (id, c) :: r =>
    let next := merge rows (id :: seen) r
    match if id ∈ seen then none else lastRow rows id with
    | some row => (c.take row :: next.1, next.2)
    | none => (c :: next.1, next.2 + 1)

section
variable (O : Outside F)

def metric (g : String) (vs : List (Val F)) : M F Unit := call ⟨g, vs⟩ fun _ => .gave ()
abbrev note (s : String) : M F Unit := metric "record_ranker_vm_rank" [.str s]

abbrev clusterV (k : Knobs F) : Val F := O.helper "VMRankerCluster::parse" [k.cluster]

/-- The call through DNS. -/
def dnsM (k : Knobs F) (req : Val F) : M F (Except (Val F) (List (Row F))) := do
  let vs := [client "dns", clusterV O k, req]
  match ← call ⟨"rank", vs⟩ (O.dns vs) with
  | .ok rows => pure (.ok rows)
  | .error _ => pure (.error (.ctor "format!" [.str "VMRanker gRPC call failed: {e}"]))

/-- `rank`: xDS if there is a client and the gate is open. If that fails and the switch is on, or without xDS, DNS. -/
def rankM (b : Built) (q : Req F) (k : Knobs F) (req : Val F) : M F (Except (Val F) (List (Row F))) := do
  let gate := [q.enc, O.helper "gate_name" [clusterV O k]]
  let use ← if b.xds then call ⟨"xds::use_xds_for_vm_ranker_cluster", gate⟩ (O.gate gate) else pure false
  if use then do
    let vs := [client "xds", clusterV O k, req]
    match ← call ⟨"rank", vs⟩ (O.xds vs) with
    | .ok rows => pure (.ok rows)
    | .error _ =>
      if k.fallback then dnsM O k req
      else pure (.error (.ctor "format!" [.str "VMRanker xDS gRPC call failed (fallback disabled): {e}"]))
  else dnsM O k req

/-- What is sent to Phoenix for the cached critic. -/
def criticReq (q : Req F) (k : Knobs F) (req blob : Val F) : Val F :=
  let over := O.helper "parse_experiment_overrides" [k.overrides]
  .struct "PredictNextActionsRequest" [
    ("metadata", O.helper "to_string" [q.requestId]),
    ("columnar_sequences", .list (if O.overridden [over, .str "critic.debias"] then q.columnar.toList else [])),
    ("client_context", .some (.struct "ClientContext" [("app_id", .ctor "as" [.str "i64", q.app])])),
    ("page_decode", .some (O.helper "page_decode_params" [q.enc])),
    ("vm_rank", .some (.struct "VmRankSpec" [
      ("vm_ranker_host", O.helper "to_string" [O.helper "host" [clusterV O k]]),
      ("eta", .ctor "as" [.str "f32", .flt k.eta]), ("prior_tau", .ctor "as" [.str "f32", .flt k.tau]),
      ("cached_critic_blob", blob), ("cached_rank_request", O.helper "encode_to_vec" [req])])),
    ("experiment_overrides", over)]

/-- `rank_with_cached_critic`: `none` if the call fails, has no result, has an error or no bytes, or cannot be decoded. -/
def criticM (q : Req F) (k : Knobs F) (req blob : Val F) : M F (Option (List (Row F))) := do
  note "cached_sent"
  let vs := [client "phoenix", q.enc, O.helper "PhoenixScorer::resolve_cluster" [q.enc], criticReq O q k req blob]
  match ← call ⟨"predict", vs⟩ (O.phoenix vs) with
  | .error _ => do note "cached_rpc_error"; pure none
  | .ok none => do note "cached_missing"; pure none
  | .ok (some r) =>
    if r.error = "" ∧ r.bytes ≠ [] then match O.decode r.bytes with
      | some rows => do note "cached_used"; pure (some rows)
      | none => do note "cached_decode_error"; pure none
    else do note "cached_error"; pure none

/-- Whether `score` tries the cached critic. -/
def wants (q : Req F) (k : Knobs F) : Bool :=
  q.reuses && k.rankerVmRank && k.cachedCritic && O.cold.fm.lt (O.cold.fm.lit 0 1) k.eta

def finish (cs : List (Cand F)) (out : List (Cand F)) (rows : List (Row F)) : M F (List (Cand F)) := do
  let r := merge rows [] ((cs.map Cand.id).zip out)
  if 0 < r.2 then metric "record_fallback" [.str "missing_candidate", .int .lit r.2]
  pure r.1

/-- The two blocks of `tokio::join!`. -/
def topicsM (b : Built) (q : Req F) (cs : List (Cand F)) (ws : Val F) : M F (Val F) :=
  let vs := [b.enc, q.enc, .list (cs.map Cand.enc), ws]
  if (O.shape q.enc).topics then .list <$> call ⟨"candidate_topics", vs⟩ (O.topics vs) else pure (.list [])
def labelsM (b : Built) (q : Req F) (cs : List (Cand F)) (ws : Val F) : M F (List (Label F)) :=
  let vs := [b.enc, q.enc, .list (cs.map Cand.enc), ws]
  if (O.shape q.enc).labels then call ⟨"post_labels", vs⟩ (O.labels vs) else pure []

/-- `both` with a typed second answer. -/
def joined {α : Type} (a : M F (Val F)) (b : M F α) : M F (Val F × α) := fun h => match a h with
  | .ok v h => match b h with
    | .ok w h => .ok (v, w) h
    | .panic h => .panic h
    | .never h => .never h
    | .stuck w => .stuck w
  | .panic h => .panic h
  | .never h => match b h with
    | .ok _ h | .never h => .never h
    | .panic h => .panic h
    | .stuck w => .stuck w
  | .stuck w => .stuck w

/-- The cached critic, if it is wanted and there is something to send. -/
def cachedM (b : Built) (q : Req F) (k : Knobs F) (req : Val F) : M F (Option (List (Row F))) :=
  if wants O q k then
    match b.phoenix, q.blob.filter (!·.isEmpty) with
    | true, some blob => criticM O q k req (.list blob)
    | _, _ => do note "cached_blob_miss"; pure none
  else pure none

/-- The reply, from the cached critic or from the ranker. -/
def replyM (b : Built) (q : Req F) (k : Knobs F) (req : Val F) : M F (Except (Val F) (List (Row F))) := do
  match ← cachedM O b q k req with
  | some rows => pure (.ok rows)
  | none => rankM O b q k req

/-- The metric for a stale history. -/
def staleM (q : Req F) : M F Unit :=
  if (O.shape q.enc).history && q.hasCached then do
    if ← call ⟨"has_recent_served_response", [q.enc]⟩ (O.recent [q.enc]) then pure () else metric "record_dpp_history_stale_cached" []
  else pure ()

/-- What `score` does with the reply. If there is none, it returns what it had. -/
def answerM (cs out : List (Cand F)) : Except (Val F) (List (Row F)) → M F (List (Cand F))
  | .ok rows => finish cs out rows
  | .error _ => do metric "record_fallback" [.str "rpc_error", usz cs.length]; pure out

/-- Without a reply from Phoenix: labels, the request and the call. -/
def askM (b : Built) (q : Req F) (k : Knobs F) (cs out : List (Cand F)) (ws : Val F) : M F (List (Cand F)) := do
  let r ← joined (topicsM O b q cs ws) (labelsM O b q cs ws)
  let vs := [(O.shape q.enc).enc, q.enc, .list (cs.map Cand.enc), .list ((labelled O out r.2).map Cand.enc), r.1, .list (r.2.map Label.enc)]
  let req ← call ⟨"build", vs⟩ (O.build vs)
  metric "record_request" [clusterV O k]
  staleM O q
  let a ← replyM O b q k req
  answerM cs (labelled O out r.2) a

/-- **`VMRanker::score`** after the cold start has answered `o`. -/
def scoreM (b : Built) (q : Req F) (k : Knobs F) (cs : List (Cand F)) (o : ColdProof.Outcome F) : M F (List (Cand F)) :=
  let out := locals O q cs o
  match cs.head?.bind (·.attached) with
  | some rows => do note "used"; finish cs out rows
  | none => askM O b q k cs out (ColdProof.flts (cs.map (weigh O q)))
end
end OutcomeProof
