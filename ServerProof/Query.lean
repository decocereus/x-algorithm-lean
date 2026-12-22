import ServerProof.Switches
import ServerProof.NewQuery

/-!
`QueryBuilder::build`, run from its text.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- `RequestContext { b3_info, query, root_span }`. -/
def contextV (b3 : X) (q : Query X) : V X :=
  .struct "RequestContext" [("b3_info", .ext b3), ("query", queryV q), ("root_span", .handle "root_span")]

/-- `tonic::Status`. -/
def statusV : Entry.Status → V X
  | .invalidArgument m => .con "Status::invalid_argument" (.str m)
  | .internal => .con "Status::internal" (.handle "format!")

namespace Services
variable (S : Services X K)

/-- `FsRecipientInputs`, what the switches are evaluated on. -/
def inputs (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) (v : Entry.ViewerData)
    (t : Option Int) (now : Int) : Entry.SwitchInputs where
  userId := p.viewerId
  countryCode := p.countryCode
  languageCode := p.languageCode
  clientAppId := p.clientAppId
  clientVersion := p.device.map (·.clientVersion)
  userRoles := v.roles
  datacenter := S.datacenter
  hasPhoneNumber := v.hasPhoneNumber
  subscriptionLevel := v.subscriptionLevel
  followerCount := v.followerCount
  resurrectionTimeMs := t
  product := rt.product
  nowMs := now
  overrides := os

/-- The arguments that `build` gives to `ScoredPostsQuery::new`. -/
def newArgs (p : Entry.ProtoQuery) (v : Entry.ViewerData) (sw : X) (predictionId requestId : Nat) : NewArgs X :=
  let d := p.device.getD {}
  { userId := p.viewerId, clientAppId := p.clientAppId, countryCode := p.countryCode, languageCode := p.languageCode
    seenIds := p.seenIds, servedIds := p.servedIds
    inNetworkOnly := p.inNetworkOnly || v.allowForYouRecommendations == some false
    isBottomRequest := p.isBottomRequest, params := ⟨sw⟩, decider := ⟨S.decide S.decider p.viewerId⟩
    userRoles := v.roles, mutedKeywords := v.mutedKeywords, followerCount := v.followerCount
    topicIds := p.topicIds, excludedTopicIds := p.excludedTopicIds, excludeVideos := p.excludeVideos
    requestId, predictionId, ipAddress := d.ipAddress, userAgent := d.userAgent
    timeZone := S.timeZone d.timeZone, deviceNetworkType := S.networkType d.networkType
    clientVersion := d.clientVersion, deviceId := d.deviceId, mobileDeviceId := d.mobileDeviceId
    mobileDeviceAdId := d.mobileDeviceAdId, subscriptionLevel := v.subscriptionLevel
    isShadowTraffic := S.isShadow sw predictionId, isPreview := p.isPreview, ageInYears := v.ageInYears
    createdAtMsec := v.createdAtMsec, pushToHomePostId := S.nonZero p.pushToHomePostId }

/-- The query that `build` returns. -/
def queryOf (p : Entry.ProtoQuery) (rt : Entry.RequestType) (v : Entry.ViewerData) (i : Entry.SwitchInputs) (sw : X)
    (predictionId requestId : Nat) (made : Int) : Query X :=
  { (S.newArgs p v sw predictionId requestId).query made with
    timeZoneName := (p.device.getD {}).timeZone
    requestType := rt
    deviceState := (p.device.getD {}).state
    resurrectionTimeMs := i.resurrectionTimeMs
    fsRecipientInputs := some i
    isUnderTheHoodRequest := p.isUnderTheHoodRequest && (S.flags sw).flags.underTheHood
    dspClientContext := p.dspClientContext }

abbrev predictionCall : Call X := ⟨.unit, "generate_request_id", []⟩
abbrev requestIdCall (n : Nat) : Call X := ⟨.unit, "resolve_request_id", [.nat n]⟩

/-- `QueryBuilder::build`. -/
def built (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) :
    M (Event X K) Empty (Except Entry.Status (Query X)) :=
  if p.viewerId = 0 then pure (.error (.invalidArgument "viewer_id must be specified"))
  else do
    let v ← S.fetchViewer p.viewerId
    let t ← S.fetchRevived p.viewerId
    let now ← S.nowMs
    let i := S.inputs p os rt v t now
    let sw ← S.evaluate i
    let predictionId ← observed predictionCall _root_.id S.predictionId
    let requestId ← observed (requestIdCall p.requestId) _root_.id (S.requestId p.requestId)
    let made ← S.nowMs
    return .ok (S.queryOf p rt v i sw predictionId requestId made)

/-- `Result<RequestContext, Status>`. -/
def builtV (b3 : X) : Except Entry.Status (Query X) → V X
  | .ok q => .ok (contextV b3 q)
  | .error s => .err (statusV s)

/-! ## The statements of `build` -/

def buildBody : Rs := match Src.build with | .fn _ _ _ (.blk b) => b | _ => .nil
def buildParams : Rs := match Src.build with | .fn _ ps _ _ => ps | _ => .nil

section
variable (b3 : X) (p : Entry.ProtoQuery) (os : List (String × String)) (name : String) (rt : Entry.RequestType)
  (v : Entry.ViewerData) (t : Option Int) (now : Int) (sw : X) (predictionId requestId : Nat)

/-- The parameters. -/
def env0 : Env X :=
  [("self", S.builder), ("b3_info", .ext b3), ("proto_query", protoV p), ("fs_overrides", enc os), ("span_name", .str name),
   ("request_type", enc rt)]

/-- After the profile calls. -/
def env1 : Env X := ("resurrection_time_ms", enc t) :: ("viewer_data", viewerV v) :: S.env0 b3 p os name rt

/-- After the inputs of the switches. -/
def env2 : Env X := ("fs_recipient_inputs", enc (S.inputs p os rt v t now)) ::
  ("in_network_only", .bool (p.inNetworkOnly || v.allowForYouRecommendations == some false)) :: S.env1 b3 p os name rt v t

/-- After the device fields. -/
def env3 : Env X := ("device_state", enc (p.device.getD {}).state) :: ("time_zone_name", .str (p.device.getD {}).timeZone) ::
  ("device_status", enc (p.device.getD {})) :: ("push_to_home_post_id", enc (S.nonZero p.pushToHomePostId)) ::
  ("params", .ext sw) :: S.env2 b3 p os name rt v t now

/-- After the IDs. -/
def env4 : Env X := ("is_shadow_traffic", .bool (S.isShadow sw predictionId)) :: ("request_id", .nat requestId) ::
  ("prediction_id", .nat predictionId) :: S.env3 b3 p os name rt v t now sw

variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X))

theorem fields_step : seq (S.world n) deep (front 1 (back 3 buildBody)) (S.env1 b3 p os name rt v t) = pure (.unit,
    ("in_network_only", .bool (p.inNetworkOnly || v.allowForYouRecommendations == some false)) :: S.env1 b3 p os name rt v t) := by
  obtain ⟨_, _, _, _, _, _, i⟩ := p
  obtain ⟨_, _, _, _, _, _, _, a⟩ := v
  cases i <;> rcases a with _ | _ | _ <;> computes

/-- The fields that `build` gives to `FsRecipientInputs`. -/
def inputFields : Rs := match front 1 (back 4 buildBody) with
  | .cons (.letS _ _ (.struct _ fs _) _) _ => fs
  | _ => .nil

def inputPart : List (String × V X) := match (enc (S.inputs p os rt v t now) : V X) with
  | .struct _ fs => fs
  | _ => []

/-- The statement that builds the inputs reads the clock in the middle. -/
theorem inputs_step : seq (S.world (n + 1)) deep (front 1 (back 4 buildBody))
      (("in_network_only", .bool (p.inNetworkOnly || v.allowForYouRecommendations == some false)) :: S.env1 b3 p os name rt v t) =
    lift S.nowMs >>= fun now => pure (.unit, S.env2 b3 p os name rt v t now) := by
  generalize e : (("in_network_only", V.bool (p.inNetworkOnly || v.allowForYouRecommendations == some false)) ::
    S.env1 b3 p os name rt v t) = env
  have before : inits (S.world (n + 1)) deep (front 12 inputFields) env = pure (S.inputPart p os rt v t 0 |>.take 12, env) := by
    subst e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, _⟩ := p
    cases d <;> cases rt <;> computes
  have time : inits (S.world (n + 1)) deep (front 1 (back 12 inputFields)) env =
      lift S.nowMs >>= fun t => pure ([("now_ms", .int t)], env) := by
    have none : lookup "SystemTime::now" env = .none := by subst e; computes
    have text : front 1 (back 12 inputFields) = .cons (.init "now_ms" (.cast (.mcall (.mcall (.mcall
        (.call (.var "SystemTime::now") .nil) "duration_since" .nil (.cons (.path "time::UNIX_EPOCH") .nil))
        "unwrap_or_default" .nil .nil) "as_millis" .nil .nil) (.ty "i64" .nil))) .nil := by computes
    rw [text]
    runs [none, S.reach_outside, program, outside, pureCall, nowMs, gives, remote]
    refine lift_observed_congr fun t => ?_
    cases t <;> runs [Option.getD_some, Option.getD_none, _root_.id, pureCall, Services.default]
  have after : inits (S.world (n + 1)) deep (back 1 (back 12 inputFields)) env = pure (S.inputPart p os rt v t 0 |>.drop 13, env) := by
    subst e; computes
  have fields : inits (S.world (n + 1)) deep inputFields env =
      lift S.nowMs >>= fun now => pure (S.inputPart p os rt v t now, env) := by
    rw [inits_split _ deep 12 _ _ (by decide), before, pure_bind]
    simp only
    rw [inits_split _ deep 1 _ _ (by decide), time]
    simp only [bind_assoc, pure_bind, after]
    rfl
  have text : front 1 (back 4 buildBody) = .cons (.letS (.var "fs_recipient_inputs") .nil
    (.struct "FsRecipientInputs" inputFields .nil) .nil) .nil := by computes
  rw [text]
  simp only [world, base] at fields
  runs [fields]
  subst e
  rfl

theorem device_step : seq (S.world n) deep (front 4 (back 6 buildBody)) (("params", .ext sw) :: S.env2 b3 p os name rt v t now) =
    pure (.unit, S.env3 b3 p os name rt v t now sw) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, _⟩ := p
  rcases d with _ | ⟨⟨_, _, _, _, _, a, _, _, _⟩, _, _, _, _, _, _, _, _⟩
  · computes
  · cases a <;> computes

/-- The query before the assignments. -/
def draft (made : Int) : Query X := (S.newArgs p v sw predictionId requestId).query made

def newCallArgs : Rs := match front 1 (back 13 buildBody) with
  | .cons (.letS _ _ (.call _ as) _) _ => as
  | _ => .nil

theorem args_step : args (S.world n) deep newCallArgs (S.env4 b3 p os name rt v t now sw predictionId requestId) =
    pure ((S.newArgs p v sw predictionId requestId).values, [], S.env4 b3 p os name rt v t now sw predictionId requestId) := by
  computes

theorem new_step : seq (S.world (n + 3)) deep (front 1 (back 13 buildBody)) (S.env4 b3 p os name rt v t now sw predictionId requestId) =
    lift S.nowMs >>= fun made => pure (.unit, ("query", queryV (S.draft p v sw predictionId requestId made)) ::
      S.env4 b3 p os name rt v t now sw predictionId requestId) := by
  have given := S.args_step b3 p os name rt v t now sw predictionId requestId (n + 3) deep
  have none : lookup "ScoredPostsQuery::new" (S.env4 b3 p os name rt v t now sw predictionId requestId) = .none := by computes
  have text : front 1 (back 13 buildBody) = .cons (.letS (.bindMut "query") .nil
    (.call (.var "ScoredPostsQuery::new") newCallArgs) .nil) .nil := by computes
  have call (env : Env X) : function (S.world (n + 3)) "ScoredPostsQuery::new" (S.newArgs p v sw predictionId requestId).values [] env =
      (lift (S.reach (n + 3) ⟨.unit, "ScoredPostsQuery::new", (S.newArgs p v sw predictionId requestId).values⟩) >>= fun r =>
        orStuck (writeBack [] r.2 env) >>= fun env => pure (r.1, env)) := by computes
  have new := (S.reach_text (n + 2) .unit "ScoredPostsQuery::new" (S.newArgs p v sw predictionId requestId).values
    Src.newQuery rfl).trans (S.new_source n _)
  rw [text]
  simp (decide := true) only [seq, eval, none, Option.isSome_none, Bool.false_eq_true, ite_false, given, pure_bind, call]
  runs [show S.reach (n + 3) _ = _ from new, gives, map_eq_pure_bind, draft]

theorem assign_step (q : Query X) (e : q.params = ⟨sw⟩) :
    seq (S.world n) deep (front 9 (back 14 buildBody)) (("query", queryV q) :: S.env4 b3 p os name rt v t now sw predictionId requestId) =
    pure (.ok (contextV b3 { q with
      timeZoneName := (p.device.getD {}).timeZone
      requestType := rt
      deviceState := (p.device.getD {}).state
      resurrectionTimeMs := t
      fsRecipientInputs := some (S.inputs p os rt v t now)
      isUnderTheHoodRequest := p.isUnderTheHoodRequest && (S.flags sw).flags.underTheHood
      dspClientContext := p.dspClientContext }),
      ("root_span", .handle "root_span") :: ("query", queryV { q with
      timeZoneName := (p.device.getD {}).timeZone
      requestType := rt
      deviceState := (p.device.getD {}).state
      resurrectionTimeMs := t
      fsRecipientInputs := some (S.inputs p os rt v t now)
      isUnderTheHoodRequest := p.isUnderTheHoodRequest && (S.flags sw).flags.underTheHood
      dspClientContext := p.dspClientContext }) :: S.env4 b3 p os name rt v t now sw predictionId requestId) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, u, _, _, _, _, _⟩ := p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ps⟩ := q
  subst e
  cases u <;> computes

theorem join_step : seq (S.world (n + 1)) deep (front 1 (back 2 buildBody)) (S.env0 b3 p os name rt) =
    lift (S.fetchViewer p.viewerId) >>= fun v => lift (S.fetchRevived p.viewerId) >>= fun t =>
      pure (.unit, S.env1 b3 p os name rt v t) := by
  have viewer := (S.reach_text n S.builder "fetch_viewer_data" [.nat p.viewerId] Src.fetchViewerData rfl).trans (S.fetch_viewer_source n p.viewerId)
  have revived := (S.reach_text n S.builder "fetch_resurrection_time" [.nat p.viewerId] Src.fetchResurrectionTime rfl).trans
    (S.fetch_revived_source n p.viewerId)
  have text : front 1 (back 2 buildBody) = .cons (.letS (.tup (.cons (.var "viewer_data") (.cons (.var "resurrection_time_ms") .nil))) .nil
    (.call (.var "tokio::join!") (.cons (.mcall (.var "self") "fetch_viewer_data" .nil (.cons (.field (.var "proto_query") "viewer_id") .nil))
      (.cons (.mcall (.var "self") "fetch_resurrection_time" .nil (.cons (.field (.var "proto_query") "viewer_id") .nil)) .nil))) .nil) .nil := by computes
  rw [text]
  simp only [builder] at viewer revived
  runs [env0, builder, protoV, viewer, revived, remote, gives, env1, beside_ends _ (S.fetchViewer_ends p.viewerId)]

theorem switches_step : seq (S.world (n + 2)) deep (front 1 (back 5 buildBody)) (S.env2 b3 p os name rt v t now) =
    lift (S.evaluate (S.inputs p os rt v t now)) >>= fun sw => pure (.unit, ("params", .ext sw) :: S.env2 b3 p os name rt v t now) := by
  have call := (S.reach_text (n + 1) S.builder "evaluate_feature_switches" [enc (S.inputs p os rt v t now)] Src.evaluateFeatureSwitches rfl).trans
    (S.evaluate_source n _)
  have text : front 1 (back 5 buildBody) = .cons (.letS (.var "params") .nil
    (.mcall (.var "self") "evaluate_feature_switches" .nil (.cons (.addr (.var "fs_recipient_inputs")) .nil)) .nil) .nil := by computes
  rw [text]
  simp only [builder] at call
  runs [env2, env1, env0, builder, show S.reach (n + 2) _ = _ from call, gives, pureCall]

theorem ids_step : seq (S.world (n + 1)) deep (front 3 (back 10 buildBody)) (S.env3 b3 p os name rt v t now sw) =
    lift (observed predictionCall _root_.id S.predictionId) >>= fun predictionId =>
    lift (observed (requestIdCall p.requestId) _root_.id (S.requestId p.requestId)) >>= fun requestId =>
      pure (.unit, S.env4 b3 p os name rt v t now sw predictionId requestId) := by
  have text : front 3 (back 10 buildBody) = .cons (.letS (.var "prediction_id") .nil (.call (.var "generate_request_id") .nil) .nil)
    (.cons (.letS (.var "request_id") .nil (.call (.var "resolve_request_id") (.cons (.field (.var "proto_query") "request_id") .nil)) .nil)
    (.cons (.letS (.var "is_shadow_traffic") .nil (.call (.var "shadow::is_shadow_traffic")
      (.cons (.addr (.var "params")) (.cons (.var "prediction_id") .nil))) .nil) .nil)) := by computes
  rw [text]
  runs [env4, env3, env2, env1, env0, protoV, S.reach_outside, program, outside, gives, pureCall]

theorem trace_step : seq (S.world n) deep (front 1 (back 1 buildBody)) (S.env0 b3 p os name rt) = pure (.unit, S.env0 b3 p os name rt) := by
  computes

/-- The first statement rejects a viewer 0. -/
theorem viewer_step : seq (S.world n) deep (front 1 buildBody) (S.env0 b3 p os name rt) =
    if p.viewerId = 0 then exit (.err (statusV (.invalidArgument "viewer_id must be specified")), S.env0 b3 p os name rt)
    else pure (.unit, S.env0 b3 p os name rt) := by
  have text : front 1 buildBody = .cons (.ite (.bin "==" (.field (.var "proto_query") "viewer_id") (.int 0 ""))
    (.blk (.cons (.semi (.ret (.call (.path "Err") (.cons (.call (.var "Status::invalid_argument")
      (.cons (.str "viewer_id must be specified") .nil)) .nil)))) .nil)) (.tup .nil)) .nil := by computes
  rw [text]
  by_cases h : p.viewerId = 0
  · runs [env0, protoV, h, statusV, pureCall, beq_self_eq_true]
  · have h' : (p.viewerId == 0) = false := by simpa using h
    runs [env0, protoV, h, h']

/-- The body of `build` after the check of the viewer. -/
theorem body_step : seq (S.world (n + 3)) deep (back 1 buildBody) (S.env0 b3 p os name rt) =
    lift (S.fetchViewer p.viewerId) >>= fun v => lift (S.fetchRevived p.viewerId) >>= fun t =>
    lift S.nowMs >>= fun now => lift (S.evaluate (S.inputs p os rt v t now)) >>= fun sw =>
    lift (observed predictionCall _root_.id S.predictionId) >>= fun predictionId =>
    lift (observed (requestIdCall p.requestId) _root_.id (S.requestId p.requestId)) >>= fun requestId =>
    lift S.nowMs >>= fun made =>
      pure (.ok (contextV b3 (S.queryOf p rt v (S.inputs p os rt v t now) sw predictionId requestId made)),
        ("root_span", .handle "root_span") ::
        ("query", queryV (S.queryOf p rt v (S.inputs p os rt v t now) sw predictionId requestId made)) ::
        S.env4 b3 p os name rt v t now sw predictionId requestId) := by
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), trace_step, pure_bind,
    show back 1 (back 1 buildBody) = back 2 buildBody by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), show n + 3 = (n + 2) + 1 from rfl, join_step]
  simp only [bind_assoc, pure_bind]
  refine step_congr rfl fun v => step_congr rfl fun t => ?_
  rw [show back 1 (back 2 buildBody) = back 3 buildBody by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), fields_step, pure_bind,
    show back 1 (back 3 buildBody) = back 4 buildBody by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide)]
  simp only
  rw [inputs_step]
  simp only [bind_assoc, pure_bind]
  refine step_congr rfl fun now => ?_
  rw [show back 1 (back 4 buildBody) = back 5 buildBody by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), show n + 2 + 1 = (n + 1) + 2 from rfl, switches_step]
  simp only [bind_assoc, pure_bind]
  refine step_congr rfl fun sw => ?_
  rw [show back 1 (back 5 buildBody) = back 6 buildBody by decide,
    seq_split _ _ 4 _ _ (by decide) (by decide) (by decide), device_step, pure_bind,
    show back 4 (back 6 buildBody) = back 10 buildBody by decide,
    seq_split _ _ 3 _ _ (by decide) (by decide) (by decide)]
  simp only
  rw [show n + 1 + 2 = (n + 2) + 1 from rfl, ids_step]
  simp only [bind_assoc, pure_bind]
  refine step_congr rfl fun predictionId => step_congr rfl fun requestId => ?_
  rw [show back 3 (back 10 buildBody) = back 13 buildBody by decide,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), show n + 2 + 1 = n + 3 from rfl, new_step]
  simp only [bind_assoc, pure_bind]
  refine step_congr rfl fun made => ?_
  rw [show back 1 (back 13 buildBody) = front 9 (back 14 buildBody) by decide]
  exact S.assign_step b3 p os name rt v t now sw predictionId requestId (n + 3) deep _ rfl

end

/-- **`QueryBuilder::build`**, from its text: it rejects viewer 0, and gives every other request the query `queryOf`,
made from what the services answered. -/
theorem build_source (n : Nat) (b3 : X) (p : Entry.ProtoQuery) (os : List (String × String)) (name : String) (rt : Entry.RequestType) :
    run (S.world (n + 3)) Src.build [S.builder, .ext b3, protoV p, enc os, .str name, enc rt] = gives (builtV b3) (S.built p os rt) := by
  have text : ∃ m r, Src.build = .fn m buildParams r (.blk buildBody) := ⟨_, _, rfl⟩
  have ps : params buildParams [S.builder, .ext b3, protoV p, enc os, .str name, enc rt] = .some (S.env0 b3 p os name rt) := by computes
  have none : mutParams buildParams = [] := by computes
  obtain ⟨m, r, text⟩ := text
  rw [text]
  simp only [run, ps, none, evalN, eval]
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), viewer_step]
  by_cases h : p.viewerId = 0
  · runs [h, built, gives, builtV]
  · simp only [h, ite_false, pure_bind]
    rw [body_step]
    runs [built, h, gives, builtV]

end Services
end ServerProof
