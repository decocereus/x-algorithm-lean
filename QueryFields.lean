import FieldProof.Cell
import FieldProof.Kinds
import FieldProof.Run
import FieldProof.Runner
import FieldProof.Runs
import FieldProof.Witness
import NetworkProof.Parsed

/-!
# Which query fields a hydrator writes, and what its failure leaves

For query-hydration-1: "Each hydrator writes only its own query fields, and its failure leaves the documented default." The release documents no
default for a failure and does not say what "own" means. So this file takes the parts one by one, from the exact text of all 35 query hydrators.

The evidence is of two kinds. All 35 `update` texts are **run**, for any two queries (`write_sets`). Of the 35 `hydrate` texts five are run. From the
others Lean only **reads** the names of the fields in the query that they return, and the kinds of `return`. That says nothing about values.

1. **Own.** Each `update` writes exactly the fields that the `hydrate` of the same hydrator names (`own_fields`). It does not follow that nobody else
   writes them: two fields have several writers in one pipeline and one has a writer on both sides of the clone (`shared_fields`).
2. **Failure.** A hydrator that is off or returns an `Err` leaves the value that was there (`failure_keeps`). For all twelve methods that value is
   `Default::default()`, **except for `served_ids`**, which the client sends (`failure_leaves`), and if no other writer answered.
3. **The clone.** Phoenix starts from what For You hydrated (`request_left`), and it fills one cell of the query of For You (`clone_shares`).
4. **An `Ok` with nothing in it** is not a failure: it writes the defaults (`ok_default`). Some hydrators turn a failure into such an `Ok`.
5. **The served history**, from its parsed lookup to the parsed filter that reads the list (`served_decides`).

So if "documented default" means `Default::default()`, the obligation is false for `served_ids` at the published switches
(`served_decides`, and `served_after_failure` for one feed). `FieldProof/` has the proofs, and
`notes/QueryFields.md` a map.
-/
namespace QueryFields
open ServerProof HandlerProof WiringProof PathProof PathProof.Site NetworkProof FieldProof
open ForYou
variable {X C D K : Type}

/-! ## 1. Own fields -/

/-- **The write set of each `update`**, from its text, for any two queries. `fields type` lists it. A listed field is copied, combined by `|=`, or set once.
Every other field of the query stays. -/
theorem write_sets (type : String) (known : type ∈ NetworkProof.Src.updates.map (·.1)) (q h : Query X) :
    ∃ q', applied type (queryV q) (queryV h) = some (queryV q') ∧ (∀ p ∈ leaves, get p q' = merged (how type p) (get p q) (get p h)) ∧
      ∀ p ∈ leaves, p ∉ fields type → get p q' = get p q :=
  ⟨effect type q h, update_text type known q h, fun _ hp => get_effect type known q h hp, fun p hp n => by
    rw [get_effect type known q h hp, how_none n]; rfl⟩

/-- `leaves` are all fields of a query. -/
theorem leaves_complete {a b : Query X} (h : ∀ p ∈ leaves, get p a = get p b) : a = b := FieldProof.leaves_complete h

/-- **Own as "what its `hydrate` fills": true for all 35.** The two lists come from two different texts. This compares names. `fields` is also what
`update` does (`write_sets`), but `fills` is only what the struct expressions of `hydrate` name. -/
theorem own_fields : FieldProof.Src.hydrates.map (·.1) = NetworkProof.Src.updates.map (·.1) ∧
    ∀ type ∈ FieldProof.Src.hydrates.map (·.1), fields type ≠ [] ∧ (∀ p, p ∈ fields type ↔ p ∈ fills type) ∧ Exit.unknown ∉ exits type ∧
      (∀ x ∈ writes type, x.1 ∈ leaves ∧ x.2 ≠ .other) := ⟨same_types, FieldProof.own_fields⟩

/-- **Own as "nobody else writes it": false.** These are all the exceptions, in the six pipelines and across the clone. -/
theorem shared_fields :
    (sharedIn forYou = [(["video_carousel_eligible"], ["ServedHistoryQueryHydrator", "VideoCarouselTapperQueryHydrator"])] ∧
      sharedIn phoenix = [(["video_carousel_hidden"],
        ["VideoCarouselSeeLessOftenQueryHydrator", "VideoCarouselBackoffQueryHydrator", "VideoCarouselBackoffScheduleQueryHydrator"])] ∧
      ∀ w ∈ [rankedFollowing, following, reverseChron, phoenixScores], sharedIn w = []) ∧
    ((leaves.filter fun p => writers forYou p ≠ [] ∧ writers phoenix p ≠ []).map fun p => (p, writers forYou p, writers phoenix p)) =
      [(["user_demographics"], ["AdsUserStateQueryHydrator"], ["UserDemographicsQueryHydrator"])] ∧
    (leaves.filter fun p => writers rankedFollowing p ≠ [] ∧ writers phoenix p ≠ []) = [] :=
  ⟨FieldProof.shared_fields, shared_across⟩

/-- **At the published switches at most one writer of each shared field can be on**, by the states in `Activation.lean`. -/
theorem shared_off : (∀ w ∈ pipelines, ∀ x ∈ sharedIn w, ((w.query ++ w.dependent).filter fun k => (fields k.type).contains x.1 &&
      (condition k).elim true fun c => decide (c.state ≠ .off)).length ≤ 1) ∧
    (forYou.query.filter fun k => k.type == "AdsUserStateQueryHydrator").map (fun k => (condition k).map (·.state)) = [some .off] := FieldProof.shared_off

/-- **The same for `on` itself, on every query**, for all components whose switches have the published defaults. -/
theorem shared_on {Q : Type} {W : Works Q C} (d : W.AtDefaults) (q : Q) :
    (∀ w ∈ pipelines, ∀ x ∈ sharedIn w, ((w.query ++ w.dependent).filter fun k => (fields k.type).contains x.1 && W.on k q).length ≤ 1) ∧
    ∀ k ∈ forYou.query, k.type = "AdsUserStateQueryHydrator" → W.on k q = false := FieldProof.shared_on d q

/-! ## 2. What a failure leaves -/

variable {W : Works (Query X) C} {w : Wiring}

/-- `said` is `none` for a hydrator that is off, and for one that returned an `Err`. A panic is not in this list: see `runner_panic`. -/
theorem no_answer {k : Built} {q : Query X} (h : (∀ q, W.on k q = false) ∨ ∀ q, ∃ e, (W.query k).hydrate q = some (.error e)) :
    said W w k q = none := by
  unfold said
  generalize (if k ∈ w.dependent then stage W w.query q else q) = q'
  unfold answer
  rcases h with h | h
  · rw [h, ite_eq_right Bool.false_ne_true]
  · obtain ⟨e, h⟩ := h q'
    rw [h]; split <;> rfl

/-- **A failure leaves the prior value**, in every pipeline and for every query, if no other writer of the field answered. So does a field without a
writer. -/
theorem failure_keeps (f : Follows W w) (m : w ∈ pipelines) {q : Query X} {p : Path} (hp : p ∈ leaves)
    (failed : ∀ k ∈ w.query ++ w.dependent, p ∈ fields k.type → said W w k q = none) : get p ((W.pipeline w).query q) = get p q :=
  unanswered_stays f m hp failed

/-- **The value of a field with one writer**: what that one returned, or the prior value. All fields but the two shared ones are like this. -/
theorem field_value (f : Follows W w) (m : w ∈ pipelines) {k : Built} (hk : k ∈ w.query ++ w.dependent) {p : Path} (hp : p ∈ fields k.type)
    (n₁ : p ≠ ["video_carousel_eligible"]) (n₂ : p ≠ ["video_carousel_hidden"]) (q : Query X) :
    get p ((W.pipeline w).query q) = (said W w k q).elim (get p q) fun r => merged (how k.type p) (get p q) (get p r) := by
  have leaf : p ∈ leaves := (by decide +kernel : ∀ w ∈ pipelines, ∀ k ∈ w.query ++ w.dependent, ∀ p ∈ fields k.type, p ∈ leaves) w m k hk p hp
  exact alone_value f m leaf (alone_but_two w m k hk p hp n₁ n₂) q

/-- **The first shared field**: if `ServedHistoryQueryHydrator` fails, `VideoCarouselTapperQueryHydrator` can still switch it on. -/
theorem eligible_value (f : Follows W forYou) {k₁ k₂ : Built} (h₁ : k₁ ∈ forYou.query) (t₁ : k₁.type = "ServedHistoryQueryHydrator")
    (h₂ : k₂ ∈ forYou.dependent) (t₂ : k₂.type = "VideoCarouselTapperQueryHydrator") (q : Query X) :
    let p := ["video_carousel_eligible"]
    let first := (said W forYou k₁ q).elim (get p q) (get p)
    get p ((W.pipeline forYou).query q) = (said W forYou k₂ q).elim first fun r => first.or (get p r) := FieldProof.eligible_value f h₁ t₁ h₂ t₂ q

/-- **The second one**: if one of the three fails, the field is what the others say. -/
theorem hidden_value (f : Follows W phoenix) {q : Query X} {b : Bool} (start : get ["video_carousel_hidden"] q = .bool b) (on : Built → Bool)
    (typed : ∀ k ∈ phoenix.query, ∀ r, ["video_carousel_hidden"] ∈ fields k.type → answer W k q = some r → get ["video_carousel_hidden"] r = .bool (on k)) :
    get ["video_carousel_hidden"] ((W.pipeline phoenix).query q) = .bool (b || (phoenix.query.filter fun k => (fields k.type).contains ["video_carousel_hidden"]).any
      fun k => (answer W k q).isSome && on k) := FieldProof.hidden_value f start on typed

/-- **Before any hydrator runs**, for all twelve methods: every field that some hydrator writes is `Default::default()`, but `served_ids` is that of the
request. -/
theorem received_fresh (T : Servers X K) {e : Entry.Endpoint} {o : X} {a : Ask} {h : History X K} {q : Query X} (is : T.sent e o a h = some q) :
    ∃ r, asked e a = some r ∧ get ["served_ids"] q = enc r.servedIds ∧ ∀ p ∈ written, p ≠ ["served_ids"] → get p q = dflt p := by
  obtain ⟨r, ask, fresh⟩ := FieldProof.received_fresh T is
  exact ⟨r, ask, fresh.served, fresh.rest⟩

/-- **So a failure leaves the default in the pipeline that the method calls**, with that one exception. -/
theorem failure_leaves (T : Servers X K) {e : Entry.Endpoint} {o : X} {a : Ask} {h : History X K} {q : Query X} (is : T.sent e o a h = some q)
    (f : Follows W (wiringOf (pipeOf e))) : ∃ r, asked e a = some r ∧ ∀ p ∈ written,
      (∀ k ∈ (wiringOf (pipeOf e)).query ++ (wiringOf (pipeOf e)).dependent, p ∈ fields k.type → said W (wiringOf (pipeOf e)) k q = none) →
      get p ((W.pipeline (wiringOf (pipeOf e))).query q) = if p = ["served_ids"] then enc r.servedIds else dflt p := FieldProof.failure_leaves T is f

/-- **The runner agrees**, from the text of `hydrate_query` and `hydrate_dependent_query`, if no hydrator that is on panics. -/
theorem runner_stage (ks : List Built) (q : Query X) (s : HydrationProof.St (Query X) C)
    (calm : ∀ k ∈ ks, W.on k q = true → ((W.query k).hydrate q).isSome = true) :
    let r : HydrationProof.Res (Query X) C (HydrationProof.Val (Query X) C) := .ok (.fut (.qry (stage W ks q))) s
    HydrationProof.callFn (HydrationProof.queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = r ∧
      HydrationProof.callFn (HydrationProof.queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s = r :=
  FieldProof.runner_stage ks q s calm

/-- **A panic leaves no query**, so no field has a default. -/
theorem runner_panic {ks : List Built} {k : Built} (hk : k ∈ ks) {q : Query X} (on : W.on k q = true) (panics : (W.query k).hydrate q = none)
    (s : HydrationProof.St (Query X) C) :
    HydrationProof.callFn (HydrationProof.queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = .ok .futPanic s ∧
    HydrationProof.callFn (HydrationProof.queryCtx C (ks.map W.queryComp)) HydrationProof.Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s =
      .ok .futPanic s := FieldProof.runner_panic hk on panics s

/-! ## 3. For You, the clone and Phoenix -/

/-- **From a request to one of the four For You methods**, however Phoenix ran. A field without an answer in either pipeline is as in the request. One that
only Phoenix failed to write has the value of For You. -/
theorem request_left {s : Site X} (d : s.Sound) (t : Faithful s) (e : Method) (n : Nat) (o : X) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h tr : History X Built} {v : V X} {outs : List (V X)}
    (done : ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, requestV o p (e.given os)] h = .ok (v, outs) tr) :
    (∃ err, v = .err (statusV err) ∧ Refused p err tr) ∨
    ∃ p' q f t₀ t₁ t₂, p = some p' ∧ tr = t₀ ++ t₁ ++ t₂ ∧ ForYouPath.Delivers s q (h ++ t₀) t₁ f ∧
      e.Shows s.server o q f (h ++ t₀ ++ t₁) v t₂ ∧ ∀ m, Left s (h ++ t₀) q p'.servedIds m := FieldProof.request_left d t e n o p os done

/-- The same for components whose `update` is the parsed text. Then nothing is assumed about `update`. -/
theorem parsed_left (s : Site X) (h : History X Built) {q : Query X} {ids : List Nat} (fresh : Fresh q ids) (m : Moment X) : Left s.parsed h q ids m :=
  left (parsed_faithful s) h fresh m

/-- **If the served history fails, the sources of For You and of Phoenix read the list of the client.** -/
theorem served_kept {s : Site X} {h : History X Built} {q : Query X} {ids : List Nat} {m : Moment X} (l : Left s h q ids m)
    (failed : ∀ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" → said (s.outer h) forYou k q = none) :
    get ["served_ids"] (later s h q) = enc ids ∧ get ["served_ids"] (deep s h m q) = enc ids := l.served failed

variable {O : Works (Query X) D} {o : Wiring}

/-- **Each field of a Phoenix hydrator inside For You or Ranked Following**, but for the two shared ones: what it returned, or the default. -/
theorem phoenix_value (fo : Follows O o) (mo : o = forYou ∨ o = rankedFollowing) (f : Follows W phoenix) {q : Query X} {ids : List Nat} (fresh : Fresh q ids)
    {k : Built} (hk : k ∈ phoenix.query ++ phoenix.dependent) {p : Path} (hp : p ∈ fields k.type) (n₁ : p ≠ ["video_carousel_hidden"])
    (n₂ : p ≠ ["user_demographics"]) : get p ((W.pipeline phoenix).query ((O.pipeline o).query q)) =
      (said W phoenix k ((O.pipeline o).query q)).elim (dflt p) fun r => merged (how k.type p) (dflt p) (get p r) :=
  FieldProof.phoenix_value fo mo f fresh hk hp n₁ n₂

/-- **`user_demographics`**: if Phoenix fails, what the ads hydrator of For You found stays. An `Ok` of Phoenix with `None` removes it. -/
theorem demographics_value (fo : Follows O forYou) (f : Follows W phoenix) {q : Query X} {ids : List Nat} (fresh : Fresh q ids) {k₁ k₂ : Built}
    (h₁ : k₁ ∈ forYou.query) (t₁ : k₁.type = "AdsUserStateQueryHydrator") (h₂ : k₂ ∈ phoenix.query) (t₂ : k₂.type = "UserDemographicsQueryHydrator") :
    get ["user_demographics"] ((W.pipeline phoenix).query ((O.pipeline forYou).query q)) =
      (said W phoenix k₂ ((O.pipeline forYou).query q)).elim ((said O forYou k₁ q).elim .none (get ["user_demographics"])) (get ["user_demographics"]) :=
  FieldProof.demographics_value fo f fresh h₁ t₁ h₂ t₂

/-- **The clone shares one cell that a hydrator writes.** `a` is the query of For You in memory. After the query stages of Phoenix it has the model for the
video carousel that Phoenix found, and all its other fields are as before. -/
theorem clone_shares (f : Follows W phoenix) (m : Heap X) (a : Held X) :
    let t := heldStage W phoenix.dependent (heldStage W phoenix.query (m, a))
    let inner := (W.pipeline phoenix).query (a.see m)
    t.2.see t.1 = inner ∧ a.see t.1 = { a.see m with hidden.videoCarouselCtrModel := inner.hidden.videoCarouselCtrModel } := FieldProof.clone_shares f m a

/-- What is in the cell then. The first model stays. A hydrator that is off or finds none changes nothing. -/
theorem cell_value (f : Follows W phoenix) (q : Query X) {k : Built} (hk : k ∈ phoenix.query) (type : k.type = "VideoCarouselCtrModelQueryHydrator") :
    ((W.pipeline phoenix).query q).hidden.videoCarouselCtrModel =
      (said W phoenix k q).elim q.hidden.videoCarouselCtrModel fun r => setOnce q.hidden.videoCarouselCtrModel r.hidden.videoCarouselCtrModel :=
  FieldProof.cell_value f q hk type

/-- **Following has another inner pipeline**, without query hydrators. It reads what Following left. -/
theorem chronological_clone (W : Works (Query X) C) (q : Query X) :
    reverseChron.query = [] ∧ reverseChron.dependent = [] ∧ (W.pipeline reverseChron).query q = q := FieldProof.chronological_clone W q

/-! ## 4. The ends of `hydrate` -/

/-- **An `Ok` with the defaults leaves the same query as an `Err` exactly if the copied fields hold their defaults already.** -/
theorem ok_default {type : String} (known : type ∈ FieldProof.Src.hydrates.map (·.1)) {q d : Query X} (empty : ∀ p ∈ fields type, get p d = dflt p)
    (typed : ∀ p ∈ fields type, how type p = some .or → ∃ b, get p q = .bool b) :
    effect type q d = q ↔ ∀ p ∈ fields type, how type p = some .copy → get p q = dflt p := FieldProof.ok_default known empty typed

/-- **In a query that no hydrator changed yet they differ for one hydrator only**, and only if the client sent `served_ids`. -/
theorem ok_default_fresh {type : String} (known : type ∈ FieldProof.Src.hydrates.map (·.1)) {q d : Query X} {ids : List Nat} (fresh : Fresh q ids)
    (empty : ∀ p ∈ fields type, get p d = dflt p) : effect type q d = q ↔ type ≠ "ServedHistoryQueryHydrator" ∨ ids = [] :=
  FieldProof.ok_default_fresh known fresh empty

/-- **Which texts have which ends.** Two have no `Err`. Three have an `Ok` that leaves some of their fields to the defaults. Eight limit the time of a call. -/
theorem ends_of_hydrate :
    typesWhere (fun t => !(exits t).contains .err) = ["IpQueryHydrator", "VideoCarouselCtrModelQueryHydrator"] ∧
    (typesWhere fun t => (exits t).any fun | .made ps => ps ≠ fields t && !(fields t).all ps.contains | _ => false).map
        (fun t => (t, (exits t).filter fun | .made ps => !(fields t).all ps.contains | _ => false)) =
      [("CachedPostsQueryHydrator", [.made []]), ("CrossAccountSeenQueryHydrator", [.made []]),
        ("UnderTheHoodSettingQueryHydrator", [.made [["under_the_hood_setting_enabled"]]])] ∧
    (FieldProof.Src.hydrates.filter fun x => limits x.2 ≠ []).map (fun x => (x.1, (limits x.2).length)) =
      [("CachedPostsQueryHydrator", 2), ("ExplicitEngagementSignalsQueryHydrator", 1), ("FollowedGrokTopicsQueryHydrator", 1),
        ("FollowedStarterPacksQueryHydrator", 1), ("ImplicitEngagementSignalsQueryHydrator", 1), ("RecentSearchQueriesQueryHydrator", 1),
        ("UserInferredGenderQueryHydrator", 1), ("UserInstalledAppsQueryHydrator", 1)] := ⟨no_error, short_ends, time_limits⟩

section
variable (d q : Query X) (yes : String → Bool) (plain : List (V X) → V X) (limit : Nat)

/-- **Too late is an `Err`**, for the text of `FollowedStarterPacksQueryHydrator`. No row in time is an `Ok` with `None`. -/
theorem packs_runs (ms : Nat) (late : Bool) (v e : V X) :
    let now r := hydrated (world d (only "fetch" r) yes plain limit) FieldProof.Src.followedStarterPacksQueryHydrator "client" q
    let timedOut := Out.ok (V.err (.str "FollowedStarterPacks MH get timed out"), []) []
    (ms < limit ∨ late = true →
      now (.returns ms late (.ok (.some v))) =
        .ok (.ok (queryV { d with hidden.followedStarterPacks := .some (plain [v, .handle "PACK_IDS"]) }), []) [] ∧
      now (.returns ms late (.ok .none)) = .ok (.ok (queryV { d with hidden.followedStarterPacks := .none }), []) [] ∧
      now (.returns ms late (.err e)) = .ok (.err e, []) [] ∧ now (.panics ms late) = .panic []) ∧
    (¬(ms < limit ∨ late = true) → (∀ w, now (.returns ms late w) = timedOut) ∧ now (.panics ms late) = timedOut) ∧ now .hangs = timedOut :=
  FieldProof.packs_runs d q yes plain limit ms late v e

/-- **The text sets no limit**, for `UserDemographicsQueryHydrator`: if the future of its client never ends, `hydrate` does not either. The client may
have a limit of its own, which this does not know. -/
theorem demographics_runs (ms : Nat) (late : Bool) (v e : V X) :
    let now r := hydrated (world d (only "fetch" r) yes plain limit) FieldProof.Src.userDemographicsQueryHydrator "client" q
    now (.returns ms late (.ok v)) = .ok (.ok (queryV { d with hidden.userDemographics := v }), []) [] ∧
    now (.returns ms late (.err e)) = .ok (.err e, []) [] ∧
    now (.panics ms late) = .panic [] ∧ now .hangs = .never [] := FieldProof.demographics_runs d q yes plain limit ms late v e

/-- **`followed_user_ids_hydrated` tells an empty answer from a failure**, for the text of `FollowedUserIdsQueryHydrator`. -/
theorem followed_runs (ms : Nat) (late : Bool) (v : V X) (e : String) :
    let now r := hydrated (world d (only "get_followed_user_ids" r) yes plain limit) FieldProof.Src.followedUserIdsQueryHydrator "socialgraph_client" q
    now (.returns ms late (.ok v)) =
      .ok (.ok (queryV { d with userFeatures.followedUserIds := v, hidden.followedUserIdsHydrated := .bool true }), []) [] ∧
    now (.returns ms late (.err (.str e))) = .ok (.err (.str e), []) [] ∧
    now (.panics ms late) = .panic [] ∧ now .hangs = .never [] := FieldProof.followed_runs d q yes plain limit ms late v e

/-- **A failure inside `hydrate` that nobody sees**, for the text of `UnderTheHoodSettingQueryHydrator`. If the gate fails, the outcome is that of a request
that did not ask it: an `Ok` with the setting, and `under_the_hood_trace_limited` is the default. -/
theorem hood_setting (prod switch frame : Bool) (gate : Remote (V X)) (ms ms' : Nat) (late late' : Bool) (b : Bool) (e : String) (e' : V X)
    (skipped : (prod && switch && frame) = false ∨ gate = .returns ms' late' (.err e')) :
    let now r := hydrated (world d (hood gate r) (asks prod switch frame) plain limit) FieldProof.Src.underTheHoodSettingQueryHydrator "strato_client" q
    now (.returns ms late (.ok (.bool b))) = .ok (.ok (queryV { d with underTheHoodSettingEnabled := b }), []) [] ∧
    now (.returns ms late (.err (.str e))) = .ok (.err (.str e), []) [] ∧ now .hangs = .never [] :=
  FieldProof.hood_setting d q plain limit prod switch frame gate ms ms' late late' b e e' skipped

/-- If the gate answers, both fields are its answer. -/
theorem hood_gate (setting : Remote (V X)) (ms : Nat) (late a b : Bool) :
    let now r := hydrated (world d (hood r setting) (asks true true true) plain limit) FieldProof.Src.underTheHoodSettingQueryHydrator "strato_client" q
    now (.returns ms late (.ok (.tup [.bool a, .bool b]))) =
      .ok (.ok (queryV { d with underTheHoodSettingEnabled := a, underTheHoodTraceLimited := b }), []) [] ∧ now .hangs = .never [] :=
  FieldProof.hood_gate d q plain limit setting ms late a b
end

/-! ## 5. The served history, from the lookup to the filter -/

/-- **The text of the lookup on every pair of answers.** An error of the lookup for this platform is an `Err`. An answer, also an empty one, is an `Ok` that
replaces five fields. `H` says what the helpers give, which are not in this text. -/
theorem served_runs (d q : Query X) (H : Helpers X) (ms ms' : Nat) (late late' : Bool) (es os : List (V X)) (e : String) :
    let others := Remote.returns ms' late' (V.list os)
    lookedUp d H (.returns ms late (.ok (.list es))) others q = .ok (.ok (queryV (servedAnswer d H es os q)), []) [] ∧
    lookedUp d H (.returns ms late (.err (.str e))) others q = .ok (.err (.str e), []) [] ∧
    lookedUp d H (.panics ms late) others q = .panic [] ∧ lookedUp d H .hangs others q = .never [] ∧
    lookedUp d H (.returns ms late (.ok (.list es))) .hangs q = .never [] := FieldProof.served_runs d q H ms ms' late late' es os e

/-- **What two flags and the list hold after For You, Ranked Following or Following.** After an error they are as before, after an answer they come from
the history. -/
theorem served_lookup (f : Follows W w) (mw : w ∈ historic) {k : Built} (hk : k ∈ w.query) (type : k.type = "ServedHistoryQueryHydrator")
    {d q : Query X} {H : Helpers X} {own : Remote (V X)} {ms' : Nat} {late' : Bool} {os : List (V X)} (on : W.on k q = true)
    (text : Says (lookedUp d H own (.returns ms' late' (.list os)) q) ((W.query k).hydrate q)) :
    let left := (W.pipeline w).query q
    (∀ ms late e, own = .returns ms late (.err (.str e)) →
      ∀ p ∈ [["served_ids"], ["who_to_follow_eligible"], ["feed_survey_eligible"]], get p left = get p q) ∧
    (∀ ms late es, own = .returns ms late (.ok (.list es)) →
      ∀ p ∈ [["served_ids"], ["who_to_follow_eligible"], ["feed_survey_eligible"]], get p left = get p (servedAnswer d H es os q)) :=
  FieldProof.served_lookup f mw hk type on text

/-- **The counterexample for every query and all posts**, at the published switches, inside For You and Ranked Following. `own` is the answer of the
lookup, `read` is the query after Phoenix, and `servedFilter` is the parsed `filter` of `PreviouslyServedPostsFilter`, which is on.

* After an error it drops the posts that the **client** listed, with their reposts and direct replies.
* After an answer it drops those that `recently_served_ids` gives, and the list of the client does not count.

This is about one filter. What the others drop, and which posts there are, is open. -/
theorem served_decides {O : Works (Query X) D} {o : Wiring} (mo : o = forYou ∨ o = rankedFollowing) (fo : Follows O o) (f : Follows W phoenix)
    (switches : O.AtDefaults ∧ W.AtDefaults) {k g : Built} (hk : k ∈ o.query) (type : k.type = "ServedHistoryQueryHydrator") (hg : g ∈ phoenix.filters)
    (gate : g.type = "PreviouslyServedPostsFilter") {d q : Query X} {H : Helpers X} {own : Remote (V X)} {ms' : Nat} {late' : Bool} {os : List (V X)}
    (text : Says (lookedUp d H own (.returns ms' late' (.list os)) q) ((O.query k).hydrate q))
    {F : Type} (fm : Bridge.FloatModel F) (b : Bridge.Query F) (cs : List (Bridge.Cand F)) :
    let read := (W.pipeline phoenix).query ((O.pipeline o).query q)
    b.served_ids = read.servedIds → W.on g read = true ∧
      (∀ ms late e, own = .returns ms late (.err (.str e)) →
        servedFilter fm b cs = some (Bridge.keeps (fun c => !(Bridge.related c).any q.servedIds.contains) cs)) ∧
      ∀ ms late es, own = .returns ms late (.ok (.list es)) →
        servedFilter fm b cs = some (Bridge.keeps (fun c => !(Bridge.related c).any (H.recent (es ++ os) q.requestTimeMs H.duration H.number).contains) cs) :=
  FieldProof.served_decides mo fo f switches hk type hg gate text fm b cs

/-- **The assumptions of `served_decides` can hold together**: a For You and a Phoenix at the published switches, whose lookup gives what the text gives, for
an error and for any history. -/
theorem decides_applies (h : Option (List Batch)) : let O := FieldProof.Example.looking h; let I := FieldProof.Example.inner none
    Follows O forYou ∧ Follows I phoenix ∧ (O.AtDefaults ∧ I.AtDefaults) ∧ (∃ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" ∧
      ∀ q, Says (lookedUp NetworkProof.Example.blank FieldProof.Example.helpers (FieldProof.Example.reply h) (.returns 1 false (.list [])) q)
        ((O.query k).hydrate q)) ∧ ∃ g ∈ phoenix.filters, g.type = "PreviouslyServedPostsFilter" := FieldProof.Example.decides_applies h

/-- **Models of the two helpers.** A history without a response in the window gives an empty list, and an empty history allows every module. -/
theorem helper_models {h : List Batch} {now : Int} {minutes : Nat} (old : ∀ b ∈ h, ∀ t, b.time = some t → t < now - minutes * 60000) (max : Nat)
    (kind : String) (gap : Int) : recentIds h now minutes max = [] ∧ eligible [] kind gap now = true := ⟨recent_old old max, eligible_empty kind gap now⟩

/-- **An edited lookup that hides its error** gives the `Ok` of an empty history. So `served_runs` depends on this line of the text. -/
theorem edited_lookup (d q : Query X) (H : Helpers X) (ms ms' : Nat) (late late' : Bool) (os : List (V X)) (e : String) :
    let W := lookupWorld d H (.returns ms late (.err (.str e))) (.returns ms' late' (.list os))
    hydrated { W with default := fun t => if t = "" then some (.list []) else W.default t } (starCalls FieldProof.Edited.forgivingLookup) "client" q =
      .ok (.ok (queryV (servedAnswer d H [] os q)), []) [] := hides_failure d q H ms ms' late late' os e

/-! ## 6. Runs of the kernel -/

/-- **The counterexample in one feed, at the published switches.** Services, sources and the filter are stand-ins. `get_for_you_feed` for a client that says it showed post 1. If the served history fails, post 1 is
dropped. If it is empty, post 1 comes back. So the failure does not leave the default. Without a list from the client the two are the same. -/
theorem served_after_failure :
    FieldProof.Example.ask none FieldProof.Example.shown = .posts [102, 140, 150] ∧ FieldProof.Example.ask (some []) FieldProof.Example.shown = .posts [101, 102, 140, 150] ∧
    FieldProof.Example.ask (some [2]) FieldProof.Example.shown = .posts [101, 140, 150] ∧ FieldProof.Example.ask none NetworkProof.Example.five = .posts [101, 102, 140, 150] :=
  ⟨FieldProof.Example.failed, FieldProof.Example.empty, FieldProof.Example.from_history, FieldProof.Example.failed_alone⟩

/-- The server of these runs meets the assumptions of `request_left`. -/
theorem example_applies (history : Option (List Nat)) : (FieldProof.Example.site history).running.Sound ∧ Faithful (FieldProof.Example.site history).running :=
  ⟨FieldProof.Example.sound history, FieldProof.Example.faithful history⟩

/-- **With more switches on, a failure can leave the value of another hydrator** in the two fields that Phoenix shares. -/
theorem shared_after_failure :
    get ["video_carousel_hidden"] (((FieldProof.Example.busy Nat fun t => if t = "VideoCarouselSeeLessOftenQueryHydrator" then .error "down" else
      if t = "VideoCarouselBackoffQueryHydrator" then .ok (FieldProof.Example.hidden false) else
      if t = "VideoCarouselBackoffScheduleQueryHydrator" then .ok (FieldProof.Example.hidden true) else .error "down").pipeline phoenix).query NetworkProof.Example.blank) =
        .bool true ∧
    get ["user_demographics"] (((FieldProof.Example.busy Nat fun _ => .error "down").pipeline phoenix).query FieldProof.Example.ads) = .some (.nat 7) ∧
    get ["user_demographics"] (((FieldProof.Example.busy Nat fun t => if t = "UserDemographicsQueryHydrator" then .ok NetworkProof.Example.blank else
      .error "down").pipeline phoenix).query FieldProof.Example.ads) = .none :=
  ⟨FieldProof.Example.hidden_after_failure, FieldProof.Example.demographics_after_failure, FieldProof.Example.demographics_after_none⟩

/-- **Two edited texts break `own_fields`**: an `update` that writes one field more, and a `hydrate` that fills one less. -/
theorem edited_own : (writesText FieldProof.Edited.writesMuted).map (·.1) = [["user_features", "blocked_user_ids"], ["user_features", "muted_user_ids"]] ∧
    fills "BlockedUserIdsQueryHydrator" = [["user_features", "blocked_user_ids"]] ∧
    exitsText FieldProof.Edited.forgetsFlag = [.err, .made [["user_features", "followed_user_ids"]]] ∧
    ["followed_user_ids_hydrated"] ∈ fields "FollowedUserIdsQueryHydrator" := FieldProof.edited_own

end QueryFields
