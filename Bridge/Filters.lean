import Bridge.Lemmas
import Bridge.SourceFilters

/-!
Stateless home-mixer filters. Each theorem runs the parsed upstream `filter`
method on an arbitrary list of candidates and shows that it keeps exactly the
candidates satisfying a specification written separately in Lean, in input
order, and returns the others in `removed`.
-/
namespace Bridge
open Src
variable {F : Type}

/-- `RetrievalSource`. `rest` holds its other fields. -/
structure Source (F : Type) where
  served : String
  rest : List (String × Val F) := []

/-- The `PostCandidate` fields these functions read. `rest` holds every other
field, so a theorem about all `Cand` covers any values there. -/
structure Cand (F : Type) where
  tweet_id : Nat
  author_id : Nat
  in_reply_to_tweet_id : Option Nat := .none
  retweeted_tweet_id : Option Nat := .none
  retweeted_user_id : Option Nat := .none
  quoted_user_id : Option Nat := .none
  conversation_id : Option Nat := .none
  subscription_author_id : Option Nat := .none
  in_network : Option Bool := .none
  ancestor_has_video : Option Bool := .none
  drop_ancillary_posts : Option Bool := .none
  author_blocks_viewer : Option Bool := .none
  quoted_author_blocks_viewer : Option Bool := .none
  nsfw_author : Option Bool := .none
  soft_nsfw : Option Bool := .none
  min_video_duration_ms : Option Int := .none
  quoted_max_video_duration_ms : Option Int := .none
  served_type : Option String := .none
  visibility_action : Option (String × List (Val F)) := .none
  score : Option F := .none
  ancestors : List Nat := []
  ancestor_users : List Nat := []
  retrieval_sources : List (Source F) := []
  rest : List (String × Val F) := []

def boolV (b : Bool) : Val F := .bool b
def i32V (n : Int) : Val F := .int .i32 n
def ctorV (s : String) : Val F := .ctor s []
def Source.enc (x : Source F) : Val F :=
  .struct "RetrievalSource" (("served_type", ctorV x.served) :: x.rest)

def Cand.fields (c : Cand F) : List (String × Val F) :=
  [("tweet_id", u64 c.tweet_id), ("author_id", u64 c.author_id),
   ("in_reply_to_tweet_id", optV u64 c.in_reply_to_tweet_id),
   ("retweeted_tweet_id", optV u64 c.retweeted_tweet_id),
   ("retweeted_user_id", optV u64 c.retweeted_user_id),
   ("quoted_user_id", optV u64 c.quoted_user_id),
   ("conversation_id", optV u64 c.conversation_id),
   ("subscription_author_id", optV u64 c.subscription_author_id),
   ("in_network", optV boolV c.in_network),
   ("ancestor_has_video", optV boolV c.ancestor_has_video),
   ("drop_ancillary_posts", optV boolV c.drop_ancillary_posts),
   ("author_blocks_viewer", optV boolV c.author_blocks_viewer),
   ("quoted_author_blocks_viewer", optV boolV c.quoted_author_blocks_viewer),
   ("nsfw_author", optV boolV c.nsfw_author), ("soft_nsfw", optV boolV c.soft_nsfw),
   ("min_video_duration_ms", optV i32V c.min_video_duration_ms),
   ("quoted_max_video_duration_ms", optV i32V c.quoted_max_video_duration_ms),
   ("served_type", optV ctorV c.served_type),
   ("visibility_action", optV (fun a => .ctor a.1 a.2) c.visibility_action),
   ("score", optV .flt c.score),
   ("ancestors", .list (c.ancestors.map u64)),
   ("ancestor_users", .list (c.ancestor_users.map u64)),
   ("retrieval_sources", .list (c.retrieval_sources.map Source.enc))] ++ c.rest

def Cand.enc (c : Cand F) : Val F := .struct "PostCandidate" c.fields

/-- The `ScoredPostsQuery` fields these functions read. -/
structure Query (F : Type) where
  user_id : Nat
  subscribed_user_ids : List Int := []
  followed_user_ids : List Int := []
  blocked_user_ids : List Int := []
  muted_user_ids : List Int := []
  served_ids : List Nat := []
  impressed_post_ids : List Nat := []
  params : List (String × Val F) := []
  rest : List (String × Val F) := []

def i64V (n : Int) : Val F := .int .i64 n

def Query.fields (q : Query F) : List (String × Val F) :=
  [("user_id", u64 q.user_id),
   ("user_features", .struct "UserFeatures"
     [("subscribed_user_ids", .list (q.subscribed_user_ids.map i64V)),
      ("followed_user_ids", .list (q.followed_user_ids.map i64V)),
      ("blocked_user_ids", .list (q.blocked_user_ids.map i64V)),
      ("muted_user_ids", .list (q.muted_user_ids.map i64V))]),
   ("served_ids", .list (q.served_ids.map u64)),
   ("impressed_post_ids", .list (q.impressed_post_ids.map u64)),
   ("params", .struct "Params" q.params)] ++ q.rest

def Query.enc (q : Query F) : Val F := .struct "ScoredPostsQuery" q.fields

/-- A `FilterResult` that keeps the candidates satisfying `p`. -/
def keeps (p : Cand F → Bool) (cs : List (Cand F)) : Val F :=
  .struct "FilterResult" [("kept", .list ((cs.filter p).map Cand.enc)),
    ("removed", .list ((cs.filter fun c => !p c).map Cand.enc))]

/-! ### `FilterResult::partition`, from its own source -/

/-- `partition` lets `removed` take the type of its field. Both are `Vec`. -/
theorem partition_fields : filterResultDecl = .structDecl "FilterResult"
    (.cons (.param (.var "kept") (.ty "Vec" (.cons (.ty "C" .nil) .nil)))
      (.cons (.param (.var "removed") (.ty "Vec" (.cons (.ty "C" .nil) .nil))) .nil)) := rfl

def partitionFn (fm : FloatModel F) := callFn { fm } "FilterResult" filterResultPartition

/-- For any closure, including one that mutates captured state. `hr` says that
the elements are values, not `&mut` references. -/
theorem partition_state (fm : FloatModel F) (xs : List (Val F)) (f : Fun F) (b : Bool)
    (s s' : Env F) (ks rs : List (Val F)) (hr : ∀ v ∈ xs, isRef v = false)
    (h : splitF f xs s = .ok (ks, rs) s') :
    partitionFn fm [.val (.list xs), .fn b f] s =
      .ok (.struct "FilterResult" [("kept", .list ks), ("removed", .list rs)]) s' := by
  simp [partitionFn, rust, filterResultPartition]
  rw [splitF_not f _ (fun st => [("keep", .closure st), ("candidates", .list xs)])
    xs ks rs s s' ?_ h]
  · simp [rust]
    cases ks <;> simp [rust]
  · intro v hv st b st' hf
    simp [rust, hf, hr v hv]

theorem partition_eq (fm : FloatModel F) (cs : List (Cand F)) (p : Cand F → Bool)
    (f : Fun F) (b : Bool) (s : Env F)
    (h : ∀ c ∈ cs, f [c.enc] s = .ok (.bool (p c)) s) :
    partitionFn fm [.val (.list (cs.map Cand.enc)), .fn b f] s = .ok (keeps p cs) s :=
  partition_state fm _ f b s s _ _ (by simp [Cand.enc, isRef]) (splitF_eq f _ p s cs h)

/-- The context of a filter that calls no other upstream function. -/
def pctx (fm : FloatModel F) (fns : List (String × (List (Arg F) → Env F → Res F (Val F))) := []) :
    Ctx F := { fm, fns := ("FilterResult::partition", partitionFn fm) :: fns }

attribute [rust] pctx run Cand.fields Query.fields

@[rust] theorem place_u64 (l n : Nat) : varPlace l (u64 n : Val F) = (l, []) := rfl

/-- Field access on an encoded candidate. -/
@[rust] theorem fieldV_cand (f : String) (c : Cand F) :
    fieldV f c.enc = assoc f c.fields := rfl
@[rust] theorem rd_cand (fm : FloatModel F) (s : Env F) (c : Cand F) :
    rd fm s c.enc = .some c.enc := rfl
@[rust] theorem coerce_cand (t : Rs) (c : Cand F) : coerce t c.enc = c.enc := by
  induction t with
  | addr t ih => exact ih
  | _ => rfl
@[rust] theorem fieldV_query (f : String) (q : Query F) :
    fieldV f q.enc = assoc f q.fields := rfl
@[rust] theorem rd_query (fm : FloatModel F) (s : Env F) (q : Query F) :
    rd fm s q.enc = .some q.enc := rfl
@[rust] theorem coerce_query (t : Rs) (q : Query F) : coerce t q.enc = q.enc := by
  induction t with
  | addr t ih => exact ih
  | _ => rfl

/-- Run a filter method on a query and candidates. The receiver is a unit
structure unless stated otherwise. -/
def runFilter (G : Ctx F) (f : Rs) (q : Query F) (cs : List (Cand F)) : Option (Val F) :=
  run G f [.ctor "Self" [], q.enc, .list (cs.map Cand.enc)]

@[rust] theorem coerce_keeps (n : String) (as : Rs) (p : Cand F → Bool) (cs : List (Cand F)) :
    coerce (.ty n as) (keeps p cs) = keeps p cs := rfl

/-! ### Equality on encoded values -/

@[rust] theorem valEq_u64 (fm : FloatModel F) (a b : Nat) :
    valEq fm (u64 a) (u64 b) = .some (a == b) := by
  have h := eqTrue_u64 fm a b
  simp only [u64, valEq, unify, ite_true, Option.map_some, eqTrue] at h ⊢
  simpa using h

@[rust] theorem valEq_u64_zero (fm : FloatModel F) (a : Nat) :
    valEq fm (u64 a) (.int .lit 0) = .some (a == 0) := by
  simp only [u64, valEq, unify, reduceCtorEq, ite_false, ite_true, Option.map_some,
    Option.some.injEq]
  by_cases h : a = 0 <;> simp [h]

@[rust] theorem valEq_optU64 (fm : FloatModel F) (a b : Option Nat) :
    valEq fm (optV u64 a) (optV u64 b) = .some (a == b) := by
  cases a <;> cases b <;> simp [optV, valEq, valEq_u64]

@[rust] theorem valEq_optBool (fm : FloatModel F) (a : Option Bool) (b : Bool) :
    valEq fm (optV boolV a) (.some (.bool b)) = .some (a == .some b) := by
  cases a <;> simp [optV, valEq, boolV]

@[rust] theorem valEq_optCtor (fm : FloatModel F) (a : Option String) (b : String) :
    valEq fm (optV ctorV a) (.some (.ctor b [])) = .some (a == .some b) := by
  cases a <;> simp [optV, valEq, ctorV]; rfl

@[rust] theorem isSome_optV {α} (fm : FloatModel F) (e : α → Val F) (a : Option α) (s : Env F) :
    M.isSome fm (optV e a) [] s = .ok (.bool a.isSome) s := by cases a <;> rfl

@[rust] theorem getD_optBool (fm : FloatModel F) (a : Option Bool) (d : Bool) (s : Env F) :
    M.unwrapOr fm (optV boolV a) [.val (.bool d)] s = .ok (.bool (a.getD d)) s := by
  cases a <;> rfl

@[rust] theorem isEmpty_map {α} (fm : FloatModel F) (e : α → Val F) (xs : List α) (s : Env F) :
    M.isEmpty fm (.list (xs.map e)) [] s = .ok (.bool xs.isEmpty) s := by cases xs <;> rfl

@[rust] theorem optV_toOption {α} (e : α → Val F) (a : Option α) (s : Env F) (fm : FloatModel F) :
    M.isNone fm (optV e a) [] s = .ok (.bool a.isNone) s := by cases a <;> rfl

@[rust] theorem iterOf_optV {α} (fm : FloatModel F) (s : Env F) (e : α → Val F) (a : Option α) :
    iterOf fm s (optV e a) = .some (a.toList.map e) := by cases a <;> rfl
@[rust] theorem coerce_set (t : Rs) (vs : List (Val F)) : coerce t (.set vs) = .set vs := by
  induction t with
  | ty => rfl
  | addr t ih => exact ih
  | _ => rfl
@[rust] theorem rd_u64 (fm : FloatModel F) (s : Env F) (n : Nat) :
    rd fm s (u64 n) = .some (u64 n) := rfl
@[rust] theorem rd_optV {α} (fm : FloatModel F) (s : Env F) (e : α → Val F) (a : Option α) :
    rd fm s (optV e a) = .some (optV e a) := by cases a <;> rfl
@[rust] theorem coerce_u64 (t : Rs) (n : Nat) : coerce t (u64 n : Val F) = u64 n := by
  induction t with
  | ty => rfl
  | addr t ih => exact ih
  | _ => rfl

/-! ### Specifications and proofs -/

theorem selfTweet_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) selfTweetFilter q cs = .some (keeps (·.author_id != q.user_id) cs) := by
  simp [runFilter, rust, selfTweetFilter]
  rw [partition_eq fm cs (·.author_id != q.user_id)]
  · simp [rust]
  · intro c _; simp [rust, bne]

theorem coreData_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) coreDataFilter q cs = .some (keeps (·.author_id != 0) cs) := by
  simp [runFilter, rust, coreDataFilter]
  rw [partition_eq fm cs (·.author_id != 0)]
  · simp [rust]
  · intro c _; simp [rust, bne]

/-- `let (removed, kept) = candidates.into_iter().partition(drop)`. -/
theorem split_drop (cs : List (Cand F)) (p d : Cand F → Bool) (f : Fun F) (s : Env F)
    (hd : ∀ c, d c = !p c) (h : ∀ c ∈ cs, f [c.enc] s = .ok (.bool (d c)) s) :
    splitF f (cs.map Cand.enc) s = .ok ((cs.filter fun c => !p c).map Cand.enc,
      (cs.filter p).map Cand.enc) s := by
  rw [splitF_eq f _ d s cs h]
  simp [funext hd]

theorem ancestorVideo_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) ancestorVideoFilter q cs =
      .some (keeps (·.ancestor_has_video != .some true) cs) := by
  simp [runFilter, rust, ancestorVideoFilter]
  rw [split_drop cs (·.ancestor_has_video != .some true) (·.ancestor_has_video == .some true)]
  · simp [rust, keeps]
  · intro c; simp [bne]
  · intro c _; simp [rust]

theorem ancillaryVf_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) ancillaryVfFilter q cs =
      .some (keeps (fun c => !c.drop_ancillary_posts.getD false) cs) := by
  simp [runFilter, rust, ancillaryVfFilter]
  rw [split_drop cs (fun c => !c.drop_ancillary_posts.getD false)
    (·.drop_ancillary_posts.getD false)]
  · simp [rust, keeps]
  · intro c; simp
  · intro c _; simp [rust]

def hasVideoFn (fm : FloatModel F) := callFn { fm } "Self" hasVideo
@[rust] theorem hasVideo_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    hasVideoFn fm [.val c.enc] s = .ok (.bool
      (c.min_video_duration_ms.isSome || c.quoted_max_video_duration_ms.isSome)) s := by
  simp [hasVideoFn, rust, hasVideo]

theorem video_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("has_video", hasVideoFn fm)]) videoFilter q cs =
      .some (keeps (fun c => c.min_video_duration_ms.isNone &&
        c.quoted_max_video_duration_ms.isNone) cs) := by
  simp [runFilter, rust, videoFilter]
  rw [partition_eq fm cs (fun c => c.min_video_duration_ms.isNone &&
        c.quoted_max_video_duration_ms.isNone)]
  · simp [rust]
  · intro c _
    simp [rust, hasVideo_eq]

end Bridge
