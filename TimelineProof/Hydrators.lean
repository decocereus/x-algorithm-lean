import TimelineProof.Hydrate

/-!
# The two hydrators as functions

`hydrate_source` and `following_source` give the value of each parsed `async fn` and the calls it
makes, for every input. `update_source` and `apply_source` do the same for the code that writes the
answers into the candidates.
-/
namespace TimelineProof
open Bridge (Rs)
open Visibility (Act)
open VisibilityFlow (Row asks)
set_option autoImplicit false

/-! ## `VFCandidateHydrator` -/

/-- The reply to one request, and the log entry it leaves. No IDs, no request. -/
def replyTo (W : World) (client : Val) (is : List Nat) (lv : String) (u : Nat) (v : Val) : Reply :=
  if is = [] then [] else W.ask client is lv u v
def callFor (client : Val) (is : List Nat) (lv : String) (u : Nat) (v : Val) : List Val :=
  if is = [] then [] else [call client is lv u v]

abbrev home : String := "SafetyLevel::TimelineHome"
abbrev recommendations : String := "SafetyLevel::TimelineHomeRecommendations"

/-- The IDs that `hydrate` sends at each level. -/
def homeAsks (cs : List Cand) : List Nat := asks .ForYou .TimelineHome (cs.map Cand.row)
def otherAsks (cs : List Cand) : List Nat :=
  asks .ForYou .TimelineHomeRecommendations (cs.map Cand.row)

/-- `all_results`: the `TimelineHome` reply is looked at first. -/
def allResults (W : World) (client : Val) (u : Nat) (v : Val) (cs : List Cand) : Reply :=
  replyTo W client (homeAsks cs) home u v ++ replyTo W client (otherAsks cs) recommendations u v

theorem fetch_ctx (W : World) : assoc "Self::fetch_vf_results" (hydrateCtx W).fns =
    some (asyncOf (baseCtx W) Src.fetchVfResults) := rfl
theorem fetch_eq (W : World) (c : Val) (is : List Nat) (lv : String) (u : Nat) (v : Val) :
    asyncOf (baseCtx W) Src.fetchVfResults [c, .list (is.map .nat), .ctor lv [], .nat u, v] =
      some (.fut (replyTo W c is lv u v).enc (callFor c is lv u v)) := by
  have := fetch_source W c is lv u v
  rw [ids] at this; rw [this]; unfold replyTo callFor; split <;> rfl

theorem extend_reply (m n : Reply) : writeMeth "extend" m.enc [n.enc] = some (n ++ m : Reply).enc := by
  simp [writeMeth, Reply.enc]

theorem read_clone (v : Val) : readMeth "clone" v [] = some v := by simp [readMeth]

/-- Running an `async fn` on parameters that fit. -/
theorem async_run (G : Ctx) (n : String) (ps r b : Rs) (vs : List Val) {s : Env} (h : frame ps vs [] = some s) :
    asyncOf G (.init "async" (.fn n ps r b)) vs = match eval G b s [] with
      | .ok v _ l | .ret v _ l => some (.fut v l)
      | _ => none := by
  simp only [asyncOf, run, h]; cases eval G b s [] <;> rfl

theorem hydrate_source (W : World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    asyncOf (hydrateCtx W) Src.hydrate [selfV strato rust, q, .list (cs.map Cand.enc)] =
      some (.fut (.list (cs.map (outcome W (allResults W client u (W.viewer q) cs))))
        (callFor client (homeAsks cs) home u (W.viewer q) ++
          callFor client (otherAsks cs) recommendations u (W.viewer q))) := by
  intro q client
  have a := collect_loop W cs [] []
  have b := fun m => write_loop W m cs []
  have gv : assoc "get_viewer" (hydrateCtx W).meths =
    some (fun v as => if as.isEmpty then some (W.viewer v) else none) := rfl
  have gp : assoc "get" (hydrateCtx W).meths = some getParam := rfl
  have c1 : assoc "EnableXaiVfClient" (hydrateCtx W).consts = some (.ctor "EnableXaiVfClient" []) := rfl
  have c2 : assoc "TimelineHome" (hydrateCtx W).consts = some (.ctor home []) := rfl
  have c3 : assoc "TimelineHomeRecommendations" (hydrateCtx W).consts = some (.ctor recommendations []) := rfl
  simp only [ids, List.map_nil, List.nil_append] at a b
  simp only [nth, hyd, bodyOf, loopBody, Src.hydrate] at a b
  have n1 : assoc "Vec::new" (hydrateCtx W).fns = none := rfl
  have n2 : assoc "Vec::with_capacity" (hydrateCtx W).fns = none := rfl
  have n3 : assoc "join" (hydrateCtx W).fns = none := rfl
  have h1 : VisibilityFlow.uniq (List.flatMap Row.homeIds (List.map Cand.row cs)) = homeAsks cs := rfl
  have h2 : VisibilityFlow.uniq (List.flatMap Row.otherIds (List.map Cand.row cs)) = otherAsks cs := rfl
  rw [Src.hydrate, async_run _ _ _ _ _ _ (s := [("candidates", .list (cs.map Cand.enc)), ("query", q), ("self", selfV strato rust)]) rfl]
  cases xai <;>
  simp [tl, writers, selfV, gv, gp, c1, c2, c3, a, b, q, client, queryV, getParam, nats_map,
    sort_dedup, fetch_ctx, fetch_eq, n1, n2, n3, extend_reply, read_clone, h1, h2, allResults]

/-! ## `VFFollowingCandidateHydrator` -/

abbrev fol (n : Nat) : Rs := nth n (bodyOf Src.followingFetch)

theorem following_round (W : World) (c : Cand) (vs : List Val) (R : Env) (l : List Val) :
    round (.var "candidate") (eval (hydrateCtx W) (loopBody (fol 3))) c.enc
      (("post_ids", .list vs) :: R) l =
    .ok unit (("post_ids", .list (vs ++ c.row.allIds.map .nat)) :: R) l := by
  rcases q : c.quoted with _ | q' <;> rcases r : c.retweeted with _ | r' <;>
    simp [tl, round, nth, fol, bodyOf, loopBody, Src.followingFetch, writers, enc_struct, Cand.fields, q, r,
      optId, ids, Cand.row, VisibilityFlow.Row.allIds]

theorem following_loop (W : World) (cs : List Cand) (vs : List Val) (R : Env) (l : List Val) :
    loop (round (.var "candidate") (eval (hydrateCtx W) (loopBody (fol 3)))) (cs.map Cand.enc)
      (("post_ids", .list vs) :: R) l =
    .ok unit (("post_ids", .list (vs ++ ((cs.map Cand.row).flatMap Row.allIds).map .nat)) :: R) l := by
  induction cs generalizing vs with
  | nil => simp [loop]
  | cons c cs ih => rw [List.map_cons, loop, following_round]; simp [ih, List.flatMap_cons]

/-- One element of what `fetch` returns: `None` after an error for the post itself. -/
def fetched (W : World) (m : Reply) (c : Cand) : Val :=
  match m.get c.id with
  | some (.err _) => .none
  | _ => .some (.struct "Visibility" [("action", optAct (fieldsOf W m c).action),
      ("reason", (fieldsOf W m c).reason), ("drop_ancillary_posts", .bool (fieldsOf W m c).ancillary)])

/-- The closure of `fetch`. -/
def closureOf : Rs → Rs
  | .call _ (.cons (.mcall (.mcall _ _ _ (.cons (.clos _ b) _)) _ _ _) _) => b
  | _ => .nil

theorem mapVals_map {α : Type} (f : Val → Option Val) (e g : α → Val) (h : ∀ a, f (e a) = some (g a))
    (as : List α) : mapVals f (as.map e) = some (as.map g) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [mapVals, h, ih]

theorem anc_field (W : World) (m : Reply) (c : Cand) : (fieldsOf W m c).ancillary = ancillary m c := by
  unfold fieldsOf; split <;> rfl

theorem following_closure (W : World) (m : Reply) (c : Cand) (R : Env) :
    enclose (.var "candidate") (eval (hydrateCtx W) (closureOf (fol 7))) (("all_results", m.enc) :: R) c.enc =
      some (fetched W m c) := by
  have f := fields_eq W m c
  have a := ancillary_source W m c
  have cid : assoc "tweet_id" c.fields = some (.nat c.id) := rfl
  have no : assoc "None" (hydrateCtx W).consts = none := rfl
  unfold fetched
  rw [enc_struct] at a
  rcases g : m.get c.id with _ | ⟨x, y⟩ | y <;> rw [g] at f <;> simp only [Option.map, Answer.enc, optVal] at f <;>
  simp [tl, enclose, nth, fol, bodyOf, closureOf, Src.followingFetch, writers, fields_ctx, anc_ctx, get_reply, enc_struct, cid, g, a, f, anc_field, Answer.enc, no]

def followingAsks (cs : List Cand) : List Nat := asks .Following .TimelineHome (cs.map Cand.row)

theorem following_source (W : World) (strato rust : Val) (u : Nat) (xai : Bool)
    (ps os : List (String × Val)) (cs : List Cand) :
    let q := queryV u xai ps os
    let client := if xai then rust else strato
    asyncOf (hydrateCtx W) Src.followingFetch [selfV strato rust, q, .list (cs.map Cand.enc)] =
      some (.fut (.ctor "Ok" [.list (cs.map (fetched W (replyTo W client (followingAsks cs) home u (W.viewer q))))])
        (callFor client (followingAsks cs) home u (W.viewer q))) := by
  intro q client
  have a := following_loop W cs []
  have b := fun m R => mapVals_map _ Cand.enc (fetched W m) (following_closure W m · R) cs
  have gv : assoc "get_viewer" (hydrateCtx W).meths =
    some (fun v as => if as.isEmpty then some (W.viewer v) else none) := rfl
  have gp : assoc "get" (hydrateCtx W).meths = some getParam := rfl
  have gr : assoc "get_result" (hydrateCtx W).meths = some (getResult W) := rfl
  have c1 : assoc "EnableXaiVfClient" (hydrateCtx W).consts = some (.ctor "EnableXaiVfClient" []) := rfl
  have c2 : assoc "TimelineHome" (hydrateCtx W).consts = some (.ctor home []) := rfl
  simp only [List.nil_append] at a
  simp only [nth, fol, bodyOf, loopBody, closureOf, Src.followingFetch] at a b
  have n1 : assoc "Vec::new" (hydrateCtx W).fns = none := rfl
  have n2 : assoc "HashMap::new" (hydrateCtx W).fns = none := rfl
  have h1 : VisibilityFlow.uniq (List.flatMap Row.allIds (List.map Cand.row cs)) = followingAsks cs := rfl
  rw [Src.followingFetch, async_run _ _ _ _ _ _ (s := [("candidates", .list (cs.map Cand.enc)), ("query", q), ("self", selfV strato rust)]) rfl]
  have em : (Val.map [] : Val) = Reply.enc [] := rfl
  have n := nats_map (followingAsks cs)
  cases xai <;> cases e : followingAsks cs <;> rw [e] at n <;> (try simp only [List.map_cons] at n) <;>
  simp [tl, writers, selfV, gv, gp, gr, c1, c2, a, b, q, client, queryV, getParam, getResult, n, em, nats_map,
    sort_dedup, n1, n2, h1, e, replyTo, callFor]

/-! ## Writing the answers back -/

/-- The candidate after the three visibility fields are set. -/
def written (a r d : Val) (fs : List (String × Val)) : Option (List (String × Val)) :=
  ((put "visibility_action" a fs).bind (put "visibility_reason" r)).bind (put "drop_ancillary_posts" d)

/-- `VFCandidateHydrator::update` copies the three fields of the hydrated candidate and nothing
else. -/
theorem update_source (W : World) (self a r d : Val) (hs fs gs : List (String × Val)) (h : written a r d fs = some gs) :
    let hydrated := .struct "PostCandidate" ([("visibility_action", a), ("visibility_reason", r), ("drop_ancillary_posts", d)] ++ hs)
    run (hydrateCtx W) Src.update [self, .struct "PostCandidate" fs, hydrated] =
      some (unit, [], [("hydrated", hydrated), ("candidate", .struct "PostCandidate" gs), ("self", self)]) := by
  simp only [written, Option.bind_eq_some_iff] at h
  obtain ⟨xs, ⟨ys, h1, h2⟩, h3⟩ := h
  simp [tl, run, Src.update, h1, h2, h3]

/-- One candidate after `VFFollowingCandidateHydrator::apply`. `None` leaves it as it was. -/
def applied : Val → Val → Option Val
  | .struct n fs, .ctor "Some" [.struct "Visibility" [("action", a), ("reason", r), ("drop_ancillary_posts", d)]] =>
    (written a r (.some d) fs).map (.struct n)
  | c, .ctor "None" [] => some c
  | _, _ => none
def appliedAll : List Val → List Val → Option (List Val)
  | c :: cs, v :: vs => match applied c v, appliedAll cs vs with
    | some c, some cs => some (c :: cs)
    | _, _ => none
  | cs, _ => some cs

theorem apply_loop (W : World) (R : Env) (cs vs gs : List Val) (h : appliedAll cs vs = some gs) :
    loopMut "candidate" (.var "visibility") (eval (hydrateCtx W) (loopBody (nth 0 (bodyOf Src.followingApply)))) cs vs R [] =
      .ok gs R [] := by
  induction cs generalizing vs gs with
  | nil => cases vs <;> simp_all [appliedAll, loopMut]
  | cons c cs ih =>
    cases vs with
    | nil => simp_all [appliedAll, loopMut]
    | cons v vs =>
      simp only [appliedAll] at h
      split at h
      · next c' cs' h1 h2 =>
        cases h
        have ih := ih _ _ h2
        simp only [nth, loopBody, bodyOf, Src.followingApply] at ih
        unfold applied at h1
        split at h1
        · simp only [written, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h1
          obtain ⟨zs, ⟨xs, ⟨ys, h1, h2⟩, h3⟩, rfl⟩ := h1
          simp [tl, loopMut, nth, loopBody, bodyOf, Src.followingApply, h1, h2, h3, ih]
        · cases h1
          simp [tl, loopMut, nth, loopBody, bodyOf, Src.followingApply, ih]
        · cases h1
      · cases h

theorem apply_source (W : World) (self q : Val) (cs vs gs : List Val) (h : appliedAll cs vs = some gs) :
    run (hydrateCtx W) Src.followingApply [self, q, .list cs, .list vs] =
      some (unit, [], [("visibility", .list vs), ("candidates", .list gs), ("_query", q), ("self", self)]) := by
  have := fun R => apply_loop W R cs vs gs h
  simp only [nth, loopBody, bodyOf, Src.followingApply] at this
  simp [tl, run, Src.followingApply, this]

end TimelineProof
