import TimelineProof.Source
import TimelineProof.Semantics
import VisibilityFlow

/-!
# What both visibility hydrators do, from their text

Everything here is proved about the parsed Rust, for every candidate list, every request and every
pair of clients. A client is an arbitrary function from the arguments of `get_result` to a map.
-/
namespace TimelineProof
open Bridge (Rs)
open Visibility (Act)
open VisibilityFlow (Row)
set_option autoImplicit false

/-! ## Values -/

def optId : Option Nat → Val
  | some n => .some (.nat n)
  | none => .none
def optBool : Option Bool → Val
  | some b => .some (.bool b)
  | none => .none
def ids (is : List Nat) : Val := .list (is.map .nat)

/-- The candidate fields that the hydrators read. `rest` is every other field. -/
structure Cand where
  id : Nat
  inNetwork : Option Bool := none
  ancestors : List Nat := []
  tombstones : List Nat := []
  quoted : Option Nat := none
  retweeted : Option Nat := none
  rest : List (String × Val) := []

def Cand.fields (c : Cand) : List (String × Val) :=
  [("tweet_id", .nat c.id), ("in_network", optBool c.inNetwork), ("ancestors", ids c.ancestors),
   ("tombstone_ancestor_ids", ids c.tombstones), ("quoted_tweet_id", optId c.quoted),
   ("retweeted_tweet_id", optId c.retweeted)] ++ c.rest
def Cand.enc (c : Cand) : Val := .struct "PostCandidate" c.fields

/-- The row of `VisibilityFlow.lean`. A missing `in_network` counts as false. -/
def Cand.row (c : Cand) : Row :=
  ⟨c.id, c.inNetwork.getD false, c.ancestors, c.tombstones, c.quoted, c.retweeted⟩

def encAct : Act → Val
  | .NotEvaluated => .ctor "Action::NotEvaluated" []
  | .Allow => .ctor "Action::Allow" []
  | .Drop => .ctor "Action::Drop" [.struct "DropReason" []]
  | .Interstitial => .ctor "Action::Interstitial" []
  | .Downrank => .ctor "Action::Downrank" []
  | .Tombstone => .ctor "Action::Tombstone" []
  | .Avoid => .ctor "Action::Avoid" []

/-- One entry of a client's reply, `Result<TweetVisibility>`. -/
inductive Answer
  | ok (action : Act) (reason : Val)
  | err (e : Val)
def visibility (a : Act) (r : Val) : Val :=
  .struct "TweetVisibility" [("action", encAct a), ("reason", r)]
def Answer.enc : Answer → Val
  | .ok a r => .ctor "Ok" [visibility a r]
  | .err e => .ctor "Err" [e]

/-- A reply: a map from IDs to results. -/
abbrev Reply := List (Nat × Answer)
def Reply.enc (m : Reply) : Val := .map (m.map fun p => (p.1, p.2.enc))
def Reply.get (m : Reply) (i : Nat) : Option Answer := (m.find? (·.1 == i)).map (·.2)

theorem get_enc (m : Reply) (i : Nat) :
    mapGet i (m.map fun p => (p.1, p.2.enc)) = (m.get i).map Answer.enc := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [List.map_cons, mapGet, Reply.get, List.find?_cons] at ih ⊢
    by_cases h : p.1 = i
    · simp [h]
    · have : (p.1 == i) = false := by simpa using h
      simp only [h, this, ite_false]; exact ih

/-! ## Linking -/

/-- The parts of the environment that no theorem here constrains. -/
structure World where
  /-- `VfClient::get_result`: client, IDs, level, user and viewer context. -/
  ask : Val → List Nat → String → Nat → Val → Reply
  /-- `GetTwitterContextViewer::get_viewer`. -/
  viewer : Val → Val
  /-- `TweetVisibility::to_visibility_reason`. -/
  reason : Val → Val
  /-- `anyhow::Error::to_string`. -/
  text : Val → Val
  /-- `PostCandidate::default()`. -/
  blank : List (String × Val)

/-- A log entry: one call of `get_result`. -/
def call (client : Val) (is : List Nat) (level : String) (user : Nat) (viewer : Val) : Val :=
  .ctor "get_result" [client, ids is, .ctor level [], .nat user, viewer]

def getResult (W : World) (c : Val) : Fn
  | [.list is, .ctor l [], .nat u, v] => (nats is).map fun is =>
      .fut (W.ask c is l u v).enc [call c is l u v]
  | _ => none

/-- `ParamsStore::get` for a feature named by its type. -/
def getParam : Val → Fn
  | .struct "Params" fs, [.ctor n []] => assoc n fs
  | _, _ => none

def baseCtx (W : World) : Ctx where
  enums := ["Action", "SafetyLevel"]
  consts := [("EnableXaiVfClient", .ctor "EnableXaiVfClient" []),
    ("TimelineHome", .ctor "SafetyLevel::TimelineHome" []),
    ("TimelineHomeRecommendations", .ctor "SafetyLevel::TimelineHomeRecommendations" [])]
  meths := [("get_result", getResult W), ("get", getParam),
    ("get_viewer", fun v as => if as.isEmpty then some (W.viewer v) else none),
    ("to_visibility_reason", fun v as => if as.isEmpty then some (W.reason v) else none),
    ("to_string", fun v as => if as.isEmpty then some (W.text v) else none)]
  dflt := fun n => if n = "PostCandidate" then W.blank else []

/-- `should_drop_ancillary` calls `should_drop_action`. -/
def ancillaryCtx (W : World) : Ctx :=
  { baseCtx W with fns := [("should_drop_action", fnOf (baseCtx W) Src.shouldDropAction)] }

def hydrateCtx (W : World) : Ctx :=
  { baseCtx W with
    fns := [("Self::fetch_vf_results", asyncOf (baseCtx W) Src.fetchVfResults),
      ("should_drop_ancillary", fnOf (ancillaryCtx W) Src.shouldDropAncillary),
      ("visibility_fields", fnOf (baseCtx W) Src.visibilityFields)] }

/-! ## The helpers -/

attribute [tl] List.reverse_cons List.length_cons List.length_nil List.drop_zero List.drop_succ_cons
  Nat.sub_self

theorem drops_source (W : World) (a : Act) :
    fnOf (baseCtx W) Src.shouldDropAction [encAct a] = some (.bool (Visibility.callerDrops a)) := by
  cases a <;> rfl

theorem fields_source (W : World) (r : Option Answer) :
    fnOf (baseCtx W) Src.visibilityFields [optVal (r.map Answer.enc)] = some (.tup (match r with
      | some (.ok a x) => [.some (encAct a), W.reason (visibility a x)]
      | _ => [.none, .none])) := by
  rcases r with _ | ⟨a, x⟩ | e <;> rfl

def Answer.blocks : Option Answer → Bool
  | some (.ok a _) => Visibility.callerDrops a
  | _ => false

/-- `should_drop_ancillary` as a function. -/
def ancillary (m : Reply) (c : Cand) : Bool :=
  (c.ancestors.any fun a => !c.tombstones.contains a && Answer.blocks (m.get a)) ||
    c.quoted.any (fun i => Answer.blocks (m.get i)) || c.retweeted.any fun i => Answer.blocks (m.get i)

theorem hasId_nat (n : Nat) (is : List Nat) : hasId n (is.map .nat) = some (is.contains n) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i = n
    · simp [hasId, h]
    · have : n ≠ i := fun e => h e.symm
      simp [hasId, h, ih, this]

/-- The body of a function. -/
def bodyOf : Rs → Rs
  | .fn _ _ _ b => b
  | .init _ f => bodyOf f
  | _ => .nil
/-- The `n`-th statement of a block. -/
def nth : Nat → Rs → Rs
  | n, .blk ss => nth n ss
  | 0, .cons h _ => h
  | n+1, .cons _ t => nth n t
  | _, r => r
/-- The body of a loop. -/
def loopBody : Rs → Rs
  | .forE _ _ b => b
  | .semi r => loopBody r
  | _ => .nil

abbrev ancEnv (m : Reply) (c : Cand) : Env := [("vf_results", m.enc), ("candidate", c.enc)]

theorem drops_ctx (W : World) :
    assoc "should_drop_action" (ancillaryCtx W).fns = some (fnOf (baseCtx W) Src.shouldDropAction) := rfl
theorem get_reply (m : Reply) (i : Nat) :
    readMeth "get" m.enc [.nat i] = some (optVal ((m.get i).map Answer.enc)) := by
  simp [readMeth, Reply.enc, get_enc]

theorem enc_struct (c : Cand) : c.enc = .struct "PostCandidate" c.fields := rfl

theorem anc_round (W : World) (m : Reply) (c : Cand) (i : Nat) (l : List Val) :
    round (.var "ancestor_id") (eval (ancillaryCtx W) (loopBody (nth 0 (bodyOf Src.shouldDropAncillary))))
      (.nat i) (ancEnv m c) l =
    if c.tombstones.contains i then .next (ancEnv m c) l
    else if Answer.blocks (m.get i) then .ret (.bool true) (ancEnv m c) l
    else .ok unit (ancEnv m c) l := by
  cases h : c.tombstones.contains i
  · rcases g : m.get i with _ | ⟨a, x⟩ | e
    case false.some.ok =>
      cases b : Visibility.callerDrops a <;>
      simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h <;>
      simp [tl, round, nth, bodyOf, loopBody, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, ids, hasId_nat, h,
        get_reply, g, Answer.enc, Answer.blocks, visibility, drops_ctx, drops_source, b]
    all_goals
      simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h
      simp [tl, round, nth, bodyOf, loopBody, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, ids, hasId_nat, h,
        get_reply, g, Answer.enc, Answer.blocks]
  · simp only [List.contains_eq_mem, decide_eq_true_eq] at h
    simp [tl, round, nth, bodyOf, loopBody, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, ids, hasId_nat, h]

theorem anc_loop (W : World) (m : Reply) (c : Cand) (is : List Nat) (l : List Val) :
    loop (round (.var "ancestor_id") (eval (ancillaryCtx W) (loopBody (nth 0 (bodyOf Src.shouldDropAncillary)))))
      (is.map .nat) (ancEnv m c) l =
    if is.any fun a => !c.tombstones.contains a && Answer.blocks (m.get a) then
      .ret (.bool true) (ancEnv m c) l else .ok unit (ancEnv m c) l := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, loop, anc_round, List.any_cons]
    cases c.tombstones.contains i <;> cases Answer.blocks (m.get i) <;> simp [ih]

/-- The statement `if let Some(id) = candidate.<f> && … { return true; }`. -/
theorem anc_optional (W : World) (m : Reply) (c : Cand) (o : Option Nat) (n : Nat)
    (h : (n = 1 ∧ o = c.quoted) ∨ (n = 2 ∧ o = c.retweeted)) (l : List Val) :
    eval (ancillaryCtx W) (nth n (bodyOf Src.shouldDropAncillary)) (ancEnv m c) l =
    if o.any fun i => Answer.blocks (m.get i) then .ret (.bool true) (ancEnv m c) l
    else .ok unit (ancEnv m c) l := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases q : c.quoted with _ | i
    · simp [tl, nth, bodyOf, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, q, optId]
    · rcases g : m.get i with _ | ⟨a, x⟩ | e
      case some.some.ok =>
        cases b : Visibility.callerDrops a <;>
        simp [tl, nth, bodyOf, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, q, optId,
          get_reply, g, Answer.enc, Answer.blocks, visibility, drops_ctx, drops_source, b]
      all_goals
        simp [tl, nth, bodyOf, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, q, optId,
          get_reply, g, Answer.enc, Answer.blocks]
  · rcases q : c.retweeted with _ | i
    · simp [tl, nth, bodyOf, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, q, optId]
    · rcases g : m.get i with _ | ⟨a, x⟩ | e
      case some.some.ok =>
        cases b : Visibility.callerDrops a <;>
        simp [tl, nth, bodyOf, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, q, optId,
          get_reply, g, Answer.enc, Answer.blocks, visibility, drops_ctx, drops_source, b]
      all_goals
        simp [tl, nth, bodyOf, Src.shouldDropAncillary, enc_struct, Cand.fields, writers, q, optId,
          get_reply, g, Answer.enc, Answer.blocks]

theorem ancillary_source (W : World) (m : Reply) (c : Cand) :
    fnOf (ancillaryCtx W) Src.shouldDropAncillary [c.enc, m.enc] = some (.bool (ancillary m c)) := by
  have h0 : eval (ancillaryCtx W) (nth 0 (bodyOf Src.shouldDropAncillary)) (ancEnv m c) [] =
      loop (round (.var "ancestor_id") (eval (ancillaryCtx W) (loopBody (nth 0 (bodyOf Src.shouldDropAncillary)))))
        (c.ancestors.map .nat) (ancEnv m c) [] := by
    rfl
  have h1 := anc_optional W m c c.quoted 1 (.inl ⟨rfl, rfl⟩) []
  have h2 := anc_optional W m c c.retweeted 2 (.inr ⟨rfl, rfl⟩) []
  rw [anc_loop] at h0
  have run : eval (ancillaryCtx W) (bodyOf Src.shouldDropAncillary) (ancEnv m c) [] =
      Res.pop 2 ((eval (ancillaryCtx W) (nth 0 (bodyOf Src.shouldDropAncillary)) (ancEnv m c) []).bind fun _ s l =>
        (eval (ancillaryCtx W) (nth 1 (bodyOf Src.shouldDropAncillary)) s l).bind fun _ s l =>
        (eval (ancillaryCtx W) (nth 2 (bodyOf Src.shouldDropAncillary)) s l).bind fun _ s l => .ok (.bool false) s l) := rfl
  rw [h0] at run
  have fin : fnOf (ancillaryCtx W) Src.shouldDropAncillary [c.enc, m.enc] =
      match eval (ancillaryCtx W) (bodyOf Src.shouldDropAncillary) (ancEnv m c) [] with
      | .ok v _ [] | .ret v _ [] => some v
      | _ => none := by
    simp only [fnOf, TimelineProof.run, Src.shouldDropAncillary, frame, bodyOf]
    cases eval _ _ _ _ with
    | ok v s l | ret v s l => cases l <;> rfl
    | _ => rfl
  rw [fin, run]
  unfold ancillary
  cases List.any c.ancestors _ <;> cases k : Option.any _ c.quoted <;> cases k2 : Option.any _ c.retweeted <;>
    simp only [k, k2] at h1 h2 <;> simp [Res.bind, Res.pop, h1, h2]

/-- What the hydrator writes for a candidate: `drop_ancillary_posts`, the action and the reason. -/
structure Fields where
  action : Option Act
  reason : Val
  ancillary : Bool
def fieldsOf (W : World) (m : Reply) (c : Cand) : Fields :=
  match m.get c.id with
  | some (.ok a x) => ⟨some a, W.reason (visibility a x), ancillary m c⟩
  | _ => ⟨none, .none, ancillary m c⟩
def optAct : Option Act → Val
  | some a => .some (encAct a)
  | none => .none

theorem fields_ctx (W : World) :
    assoc "visibility_fields" (hydrateCtx W).fns = some (fnOf (baseCtx W) Src.visibilityFields) := rfl
theorem anc_ctx (W : World) : assoc "should_drop_ancillary" (hydrateCtx W).fns =
    some (fnOf (ancillaryCtx W) Src.shouldDropAncillary) := rfl
theorem fields_eq (W : World) (m : Reply) (c : Cand) :
    fnOf (baseCtx W) Src.visibilityFields [optVal ((m.get c.id).map Answer.enc)] =
      some (.tup [optAct (fieldsOf W m c).action, (fieldsOf W m c).reason]) := by
  rw [fields_source, fieldsOf]; rcases m.get c.id with _ | ⟨a, x⟩ | e <;> rfl

/-! ## `VFCandidateHydrator::hydrate` -/

abbrev hyd (n : Nat) : Rs := nth n (bodyOf Src.hydrate)

theorem ancestors_loop (W : World) (v : Val) (is : List Nat) (vs : List Val) (R : Env) (l : List Val) :
    loop (round (.var "ancestor_id") (eval (hydrateCtx W) (loopBody (nth 1 (loopBody (hyd 5))))))
      (is.map .nat) (("candidate", v) :: ("oon_ids", .list vs) :: R) l =
    .ok unit (("candidate", v) :: ("oon_ids", .list (vs ++ is.map .nat)) :: R) l := by
  induction is generalizing vs with
  | nil => simp [loop]
  | cons i is ih =>
    have : round (.var "ancestor_id") (eval (hydrateCtx W) (loopBody (nth 1 (loopBody (hyd 5))))) (.nat i)
        (("candidate", v) :: ("oon_ids", .list vs) :: R) l =
        .ok unit (("candidate", v) :: ("oon_ids", .list (vs ++ [.nat i])) :: R) l := by
      simp [tl, round, nth, hyd, bodyOf, loopBody, Src.hydrate, writers]
    rw [List.map_cons, loop, this]
    simp [ih]

theorem collect_round (W : World) (c : Cand) (xs ys : List Nat) (R : Env) (l : List Val) :
    round (.var "candidate") (eval (hydrateCtx W) (loopBody (hyd 5))) c.enc
      (("oon_ids", ids xs) :: ("in_network_ids", ids ys) :: R) l =
    .ok unit (("oon_ids", ids (xs ++ c.row.otherIds)) :: ("in_network_ids", ids (ys ++ c.row.homeIds)) :: R) l := by
  have a := ancestors_loop W
  simp only [nth, hyd, bodyOf, loopBody, Src.hydrate] at a
  rcases n : c.inNetwork with _ | _ | _ <;> rcases q : c.quoted with _ | q' <;> rcases r : c.retweeted with _ | r' <;>
    simp [tl, round, nth, hyd, bodyOf, loopBody, Src.hydrate, writers, enc_struct, Cand.fields, n, q, r, optId, optBool, ids, Cand.row,
      VisibilityFlow.Row.otherIds, VisibilityFlow.Row.homeIds, a]

theorem collect_loop (W : World) (cs : List Cand) (xs ys : List Nat) (R : Env) (l : List Val) :
    loop (round (.var "candidate") (eval (hydrateCtx W) (loopBody (hyd 5)))) (cs.map Cand.enc)
      (("oon_ids", ids xs) :: ("in_network_ids", ids ys) :: R) l =
    .ok unit (("oon_ids", ids (xs ++ (cs.map Cand.row).flatMap VisibilityFlow.Row.otherIds)) ::
      ("in_network_ids", ids (ys ++ (cs.map Cand.row).flatMap VisibilityFlow.Row.homeIds)) :: R) l := by
  induction cs generalizing xs ys with
  | nil => simp [loop]
  | cons c cs ih => rw [List.map_cons, loop, collect_round]; simp [ih, List.flatMap_cons]

/-- One element of the vector that `hydrate` returns. -/
def outcome (W : World) (m : Reply) (c : Cand) : Val :=
  match m.get c.id with
  | some (.err e) => .ctor "Err" [W.text e]
  | _ => .ctor "Ok" [.struct "PostCandidate" ([("visibility_action", optAct (fieldsOf W m c).action),
      ("visibility_reason", (fieldsOf W m c).reason),
      ("drop_ancillary_posts", .some (.bool (fieldsOf W m c).ancillary))] ++ W.blank)]

theorem read_text (v : Val) : readMeth "to_string" v [] = none := by simp [readMeth]

theorem write_round (W : World) (m : Reply) (c : Cand) (hs : List Val) (R : Env) (l : List Val) :
    round (.var "candidate") (eval (hydrateCtx W) (loopBody (hyd 16))) c.enc
      (("hydrated_candidates", .list hs) :: ("all_results", m.enc) :: R) l =
    .ok unit (("hydrated_candidates", .list (hs ++ [outcome W m c])) :: ("all_results", m.enc) :: R) l := by
  have f := fields_eq W m c
  have a := ancillary_source W m c
  have cid : assoc "tweet_id" c.fields = some (.nat c.id) := rfl
  have o : (fieldsOf W m c).ancillary = ancillary m c := by unfold fieldsOf; split <;> rfl
  have ts : assoc "to_string" (hydrateCtx W).meths =
    some (fun v as => if as.isEmpty then some (W.text v) else none) := rfl
  have df : (hydrateCtx W).dflt "PostCandidate" = W.blank := rfl
  unfold outcome
  rw [enc_struct] at a
  rcases g : m.get c.id with _ | ⟨x, y⟩ | y <;> rw [g] at f <;> simp only [Option.map, Answer.enc, optVal] at f <;>
  simp [tl, round, nth, hyd, bodyOf, loopBody, Src.hydrate, writers, fields_ctx, anc_ctx, get_reply, enc_struct, cid, g, a, f, o, Answer.enc, ts, df,
    read_text]

theorem write_loop (W : World) (m : Reply) (cs : List Cand) (hs : List Val) (R : Env) (l : List Val) :
    loop (round (.var "candidate") (eval (hydrateCtx W) (loopBody (hyd 16)))) (cs.map Cand.enc)
      (("hydrated_candidates", .list hs) :: ("all_results", m.enc) :: R) l =
    .ok unit (("hydrated_candidates", .list (hs ++ cs.map (outcome W m))) :: ("all_results", m.enc) :: R) l := by
  induction cs generalizing hs with
  | nil => simp [loop]
  | cons c cs ih => rw [List.map_cons, loop, write_round]; simp [ih]

/-! ### Sorting and removing repeats -/

theorem nats_map (is : List Nat) : nats (is.map .nat) = some is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [nats, ih]

theorem mem_insert (i j : Nat) (js : List Nat) : j ∈ insertSorted i js ↔ j = i ∨ j ∈ js := by
  induction js with
  | nil => simp [insertSorted]
  | cons k ks ih => unfold insertSorted; split <;> simp_all; grind
theorem mem_sorted (is : List Nat) (j : Nat) : j ∈ sorted is ↔ j ∈ is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sorted, List.foldr_cons, mem_insert] at *; simp [ih]
theorem sorted_le (is : List Nat) : (sorted is).Pairwise (· ≤ ·) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    show (insertSorted i (sorted is)).Pairwise _
    generalize sorted is = js at ih
    induction js with
    | nil => simp [insertSorted]
    | cons k ks ih2 =>
      have ⟨h1, h2⟩ := List.pairwise_cons.1 ih
      unfold insertSorted
      split
      · exact List.pairwise_cons.2 ⟨by grind, ih⟩
      · exact List.pairwise_cons.2 ⟨by intro a m; rcases (mem_insert ..).1 m with rfl | m <;> grind, ih2 h2⟩
theorem mem_dedup (is : List Nat) (j : Nat) : j ∈ dedup is ↔ j ∈ is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold dedup
    cases h : dedup is with
    | nil => rw [h] at ih; simp_all
    | cons k ks => rw [h] at ih; dsimp only; split <;> grind
theorem dedup_lt (is : List Nat) (h : is.Pairwise (· ≤ ·)) : (dedup is).Pairwise (· < ·) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := ih h2
    have m := mem_dedup is
    unfold dedup
    cases e : dedup is with
    | nil => simp
    | cons k ks =>
      rw [e] at ih m
      dsimp only; split
      · exact ih
      · next ne =>
        have lt : i < k := by have := h1 k ((m k).1 (by simp)); omega
        refine List.pairwise_cons.2 ⟨fun a ha => ?_, ih⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact lt
        · exact Nat.lt_trans lt ((List.pairwise_cons.1 ih).1 a ha)

/-- An increasing list is determined by its members. -/
theorem increasing_unique {xs ys : List Nat} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys :=
  List.Perm.eq_of_pairwise (fun a b _ _ => by intro h k; omega) hx hy
    ((List.perm_ext_iff_of_nodup (hx.imp Nat.ne_of_lt) (hy.imp Nat.ne_of_lt)).2 h)

/-- `sort_unstable` then `dedup` is `VisibilityFlow.uniq`. -/
theorem sort_dedup (is : List Nat) : dedup (sorted is) = VisibilityFlow.uniq is :=
  increasing_unique (dedup_lt _ (sorted_le is)) (VisibilityFlow.uniq_sorted is) fun i => by
    rw [mem_dedup, mem_sorted, VisibilityFlow.uniq_mem]

/-! ### The whole function -/

/-- `ScoredPostsQuery`, as far as the hydrators read it. `other` is every other field. -/
def queryV (user : Nat) (xai : Bool) (params other : List (String × Val)) : Val :=
  .struct "ScoredPostsQuery" ([("user_id", .nat user),
    ("params", .struct "Params" (("EnableXaiVfClient", .bool xai) :: params))] ++ other)
/-- Either hydrator. `strato` and `rust` are its two clients. -/
def selfV (strato rust : Val) : Val :=
  .struct "Self" [("strato_vf_client", strato), ("xai_vf_client", rust)]

/-- `fetch_vf_results`. No IDs, no call. -/
theorem fetch_source (W : World) (c : Val) (is : List Nat) (lv : String) (u : Nat) (v : Val) :
    asyncOf (baseCtx W) Src.fetchVfResults [c, ids is, .ctor lv [], .nat u, v] =
      some (if is = [] then .fut (.map []) [] else .fut (W.ask c is lv u v).enc [call c is lv u v]) := by
  cases is with
  | nil => rfl
  | cons i is =>
    have g : assoc "get_result" (baseCtx W).meths = some (getResult W) := rfl
    have n := nats_map (i :: is)
    simp only [List.map_cons] at n
    simp [asyncOf, run, tl, Src.fetchVfResults, writers, ids, g, getResult, n]

end TimelineProof
