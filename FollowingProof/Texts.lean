import FollowingProof.Semantics

/-!
The functions of `FollowingProof/Source.lean` that make no calls, run from their text.
-/
namespace FollowingProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X : Type} (F : Facts X) (post : Rs)

/-! ## The conditions -/

/-- `is_ads_only_timeline`. -/
def Facts.only (q : Query X) : Bool := F.adsOnly q.params.x && (F.viewers q.params.x).contains q.userId

/-- The followed accounts of a query, as its field holds them. -/
def followed (q : Query X) : V X := q.userFeatures.followedUserIds

/-- The query as a struct whose fields are only looked up. `gs` are those of its `user_features`. -/
structure Read (q : Query X) (fs gs : List (String × V X)) : Prop where
  eq : queryV q = .struct "ScoredPostsQuery" fs
  user : lookup "user_id" fs = some (.nat q.userId)
  params : lookup "params" fs = some (.ext q.params.x)
  features : lookup "user_features" fs = some (.struct "UserFeatures" gs)
  follows : lookup "followed_user_ids" gs = some (followed q)
  cell : lookup "following_pagination_meta" fs = some q.hidden.followingPaginationMeta

theorem read (q : Query X) : ∃ fs gs, Read q fs gs := ⟨q.fields, (match (enc q.userFeatures : V X) with | .struct _ gs => gs | _ => []), rfl, by computes, by computes, by computes, by computes, by computes⟩

/-- Run `ev` on concrete syntax. -/
macro "evals" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (decide := true) (maxSteps := 10000000) only [fnRun, ev, evs, stmts, inits, params, mutParams, lookup, replace, leave, bindParams, matchPat,
    matchPat.matchAll, payload, bound, deeper, fieldOf, placeOf, writeAt, withField, higher, lib, natOp, castTo, unwrapOr, orDefault, defaultOf, fromField,
    inserted, structOf, signed, optV, f64V, f32V, enumV,
    Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none, Option.isNone_none, Option.or_some, Option.none_or, Option.or_none, Option.some_or,
    List.mapM_nil, List.mapM_cons, Option.pure_def, Option.bind_eq_bind, List.append_nil, List.nil_append, List.cons_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.add_sub_cancel_left, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or,
    Bool.false_eq_true, ite_true, ite_false, $ls,*])

/-! ## Closures over a list -/

section
variable {F} {fns : Fns X} {env : Env X} {r ps b : Rs} {α : Type} {as : List α} {g : α → V X}

/-- What a closure of one parameter gives for `w`. -/
abbrev applied (F : Facts X) (fns : Fns X) (ps b : Rs) (env : Env X) (w : V X) : Option (V X) :=
  (bindParams ps [w]).bind fun b' => (ev F fns b (b' ++ env)).map (·.1)

theorem mapM_each {β : Type} {k : V X → Option β} {h : α → β} (each : ∀ a, k (g a) = some (h a)) (as : List α) :
    (as.map g).mapM k = some (as.map h) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [each, ih]

theorem same_text {v : V X} {m : String} (is : m = "iter" ∨ m = "into_iter" ∨ m = "collect") (recv : ev F fns r env = some (v, env)) :
    ev F fns (.mcall r m .nil .nil) env = some (v, env) := by
  rcases is with rfl | rfl | rfl <;> evals [recv]

theorem map_text {h : α → V X} (recv : ev F fns r env = some (.list (as.map g), env)) (each : ∀ a, applied F fns ps b env (g a) = some (h a)) :
    ev F fns (.mcall r "map" .nil (.cons (.clos ps b) .nil)) env = some (.list (as.map h), env) := by
  rw [ev, recv]
  simp only [Option.bind_some, higher, ite_true, mapM_each each, Option.map_some]

theorem filter_text {h : α → Bool} (recv : ev F fns r env = some (.list (as.map g), env)) (each : ∀ a, applied F fns ps b env (g a) = some (.bool (h a))) :
    ev F fns (.mcall r "filter" .nil (.cons (.clos ps b) .nil)) env = some (.list ((as.filter h).map g), env) := by
  rw [ev, recv]
  simp (decide := true) only [Option.bind_some, higher, ite_true, ite_false]
  rw [mapM_each (h := fun a => (g a, h a)) fun a => by have e := each a; unfold applied at e; rw [e]; rfl]
  simp only [Option.map_some, List.filter_map, List.map_map]
  rfl

theorem filter_map_text {h : α → Option (V X)} (recv : ev F fns r env = some (.list (as.map g), env))
    (each : ∀ a, applied F fns ps b env (g a) = some (optV id (h a))) :
    ev F fns (.mcall r "filter_map" .nil (.cons (.clos ps b) .nil)) env = some (.list (as.filterMap h), env) := by
  rw [ev, recv]
  simp (decide := true) only [Option.bind_some, higher, ite_true, ite_false]
  rw [mapM_each (h := h) fun a => by have e := each a; unfold applied at e; rw [e]; cases h a <;> rfl]
  simp only [Option.map_some, List.filterMap_map]
  rfl
end

theorem any_nats (ns : List Nat) (n : Nat) : (ns.map (V.nat (X := X))).any (isNat n) = ns.contains n := by
  induction ns with
  | nil => rfl
  | cons m ns ih => rw [List.map_cons, List.any_cons, ih, List.contains_cons]; congr 1; exact Bool.beq_comm

/-- A call that reaches a parsed function. -/
theorem level_call {n : Nat} {f : String} {t : Rs} {as : List (V X)} {v : V X} (is : named post f = some t)
    (runs : fnRun F (level F post n) t as = some (v, [])) : level F post (n + 1) f as = some v := by
  simp only [level, is, Option.bind_some, runs, ite_true]

theorem ads_only_text (n : Nat) (q : Query X) : fnRun F (level F post n) Src.isAdsOnly [queryV q] = some (.bool (F.only q), []) := by
  obtain ⟨fs, gs, h⟩ := read q
  rw [h.eq]
  cases e : F.adsOnly q.params.x <;> evals [Src.isAdsOnly, h.params, h.user, e, natsV, any_nats, Facts.only, Bool.true_and, Bool.false_and]

/-- **The source is on** if the viewer follows someone and the timeline is not ads-only. The list of followed accounts must be
a list. -/
theorem enable_text (n : Nat) (me : V X) (q : Query X) {ids : List (V X)} (list : followed q = .list ids) :
    fnRun F (level F post (n + 1)) Src.enable [me, queryV q] = some (.bool (!ids.isEmpty && !F.only q), []) := by
  have ads := level_call F post (f := "is_ads_only_timeline") rfl (ads_only_text F post n q)
  obtain ⟨fs, gs, h⟩ := read q
  have l := h.follows
  rw [list] at l
  rw [h.eq] at ads ⊢
  cases ids <;> evals [Src.enable, h.features, l, ads, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and]

theorem night_owl_text (fns : Fns X) (me : V X) (q : Query X) {ids : List (V X)} (list : followed q = .list ids) :
    fnRun F fns Src.nightOwlEnable [me, queryV q] = some (.bool (!ids.isEmpty), []) := by
  obtain ⟨fs, gs, h⟩ := read q
  have l := h.follows
  rw [list] at l
  rw [h.eq]
  evals [Src.nightOwlEnable, h.features, l]

/-- `FollowedUserIdsQueryHydrator` is on if the query lists no followed account yet. -/
theorem followed_text (fns : Fns X) (me : V X) (q : Query X) {ids : List (V X)} (list : followed q = .list ids) :
    fnRun F fns Src.followedEnable [me, queryV q] = some (.bool ids.isEmpty, []) := by
  obtain ⟨fs, gs, h⟩ := read q
  have l := h.follows
  rw [list] at l
  rw [h.eq]
  evals [Src.followedEnable, h.features, l]

/-! ## The limit -/

theorem limit_text (n : Nat) : level F post (n + 2) "FOLLOWING_POST_FETCH_SIZE" [] = some (.nat 101) := by
  rfl

/-! ## Screen names -/

/-- A candidate as a struct whose fields are only looked up. -/
structure CandRead (c : Entry.Candidate) (fs : List (String × V X)) : Prop where
  eq : candV c = .struct "PostCandidate" fs
  tweet : lookup "tweet_id" fs = some (.nat c.tweetId)
  author : lookup "author_id" fs = some (.nat c.authorId)
  retweeted : lookup "retweeted_tweet_id" fs = some (optV .nat c.retweetedTweetId)
  retweetedUser : lookup "retweeted_user_id" fs = some (optV .nat c.retweetedUserId)
  reply : lookup "in_reply_to_tweet_id" fs = some (optV .nat c.inReplyToTweetId)
  score : lookup "score" fs = some (optV f64V c.score)
  network : lookup "in_network" fs = some (optV .bool c.inNetwork)
  served : lookup "served_type" fs = some (optV (enumV "ServedType") c.servedType)
  scored : lookup "last_scored_at_ms" fs = some (optV .nat c.lastScoredAtMs)
  prediction : lookup "prediction_request_id" fs = some (optV .nat c.predictionRequestId)
  ancestors : lookup "ancestors" fs = some (natsV c.ancestors)
  tombstones : lookup "tombstone_ancestor_ids" fs = some (natsV c.tombstoneAncestorIds)
  ancestorUsers : lookup "ancestor_users" fs = some (natsV c.ancestorUsers)
  quoted : lookup "quoted_user_id" fs = some (optV .nat c.quotedUserId)
  name : lookup "author_screen_name" fs = some (optV .str c.authorScreenName)
  retweetedName : lookup "retweeted_screen_name" fs = some (optV .str c.retweetedScreenName)
  reason : lookup "visibility_reason" fs = some (optV (fun r => .con "vf::FilteredReason" (.nat r)) c.visibilityReason)
  metrics : lookup "tweet_type_metrics" fs = some (optV natsV c.tweetTypeMetrics)
  replied : lookup "following_replied_user_ids" fs = some (natsV c.followingRepliedUserIds)
  verdict : lookup "brand_safety_verdict" fs = some (optV (enumV "BrandSafetyVerdict") c.brandSafetyVerdict)
  sfa : lookup "sfa_score" fs = some (optV f64V c.sfaScore)
  labels : lookup "safety_labels" fs = some (.list (c.safetyLabels.map fun l => .struct "SafetyLabelInfo" [("label_type", .int l)]))
  text : lookup "tweet_text" fs = some (.str c.tweetText)

theorem candRead (c : Entry.Candidate) : ∃ fs, CandRead (X := X) c fs :=
  ⟨_, rfl, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes,
    by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes,
    by computes, by computes⟩

/-- `get_screen_names` is the function of `Entry.lean`. The reposted author wins a shared key. -/
theorem names_text (fns : Fns X) (c : Entry.Candidate) : fnRun F fns Src.screenNames [candV c] = some (mapV (Entry.screenNames c), []) := by
  obtain ⟨fs, h⟩ := candRead (X := X) c
  rw [h.eq]
  have a := h.author; have n := h.name; have m := h.retweetedName; have u := h.retweetedUser
  clear h
  unfold Entry.screenNames
  generalize c.authorScreenName = n' at n ⊢
  generalize c.retweetedScreenName = m' at m ⊢
  generalize c.retweetedUserId = u' at u ⊢
  rcases n' with _ | n' <;> rcases m' with _ | m' <;> rcases u' with _ | u' <;> simp only [optV] at n m u <;>
    evals [Src.screenNames, a, n, m, u, asMap_enc, Option.toList, List.filter_nil, List.filter_cons] <;> rfl

end FollowingProof
