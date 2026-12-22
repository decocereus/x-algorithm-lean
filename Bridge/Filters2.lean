import Bridge.Filters
import Ranking

/-! Filters that read enums, hash sets, casts, feature parameters or other
upstream helpers. -/
namespace Bridge
open Src
variable {F : Type}

/-! ### Visibility, NSFW and network filters -/

/-- The variants of `Action` that `should_drop_action` lists. -/
def actions : List String :=
  ["Action::Allow", "Action::Interstitial", "Action::Avoid", "Action::Downrank",
   "Action::Drop", "Action::Tombstone", "Action::NotEvaluated"]

/-- `Action::Drop` carries one field and the others none. -/
def actionWf (a : String × List (Val F)) : Prop :=
  a.1 ∈ actions ∧ (a.1 = "Action::Drop" ↔ a.2.length = 1)

def dropAction (n : String) : Bool :=
  n == "Action::Drop" || n == "Action::Tombstone" || n == "Action::NotEvaluated"

def shouldDropFn (fm : FloatModel F) := callFn { fm } "Self" shouldDropAction
theorem shouldDrop_eq (fm : FloatModel F) (a : String × List (Val F)) (s : Env F)
    (h : actionWf a) :
    shouldDropFn fm [.val (.ctor a.1 a.2)] s = .ok (.bool (dropAction a.1)) s := by
  obtain ⟨n, as⟩ := a
  obtain ⟨hn, hd⟩ := h
  simp only [actions, List.mem_cons, List.not_mem_nil, or_false] at hn hd
  rcases hn with h | h | h | h | h | h | h <;> subst h <;>
    simp [shouldDropFn, rust, shouldDropAction, dropAction]
  simp at hd
  match as, hd with
  | [x], _ => simp [rust]

theorem vf_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F))
    (wf : ∀ c ∈ cs, ∀ a, c.visibility_action = .some a → actionWf a) :
    runFilter (pctx fm [("should_drop_action", shouldDropFn fm)]) vfFilter q cs =
      .some (keeps (fun c => c.visibility_action.all fun a => !dropAction a.1) cs) := by
  simp [runFilter, rust, vfFilter]
  rw [split_drop cs (fun c => c.visibility_action.all fun a => !dropAction a.1)
    (fun c => c.visibility_action.any fun a => dropAction a.1)]
  · simp [rust, keeps]
  · intro c; cases c.visibility_action <;> simp
  · intro c hc
    cases h : c.visibility_action with
    | none => simp [rust, h]
    | some a => simp [rust, h, shouldDrop_eq fm a _ (wf c hc a h)]

theorem oonNsfw_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) oonNsfwFilter q cs =
      .some (keeps (fun c => !(c.served_type == .some "ServedType::ForYouSimclusters" &&
        c.in_network == .some false && c.nsfw_author == .some true)) cs) := by
  simp only [runFilter]
  simp [rust, oonNsfwFilter]
  rw [partition_eq fm cs (fun c => !(c.served_type == .some "ServedType::ForYouSimclusters" &&
        c.in_network == .some false && c.nsfw_author == .some true))]
  · simp [rust]
  · intro c _
    simp [rust]
    grind

def softSpec (c : Cand F) : Bool := !(c.in_network == .some false && c.soft_nsfw == .some true)

theorem softNsfw_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) softNsfwFilter q cs = .some (keeps softSpec cs) := by
  simp [runFilter, rust, softNsfwFilter]
  rw [partition_eq fm cs softSpec]
  · simp [rust]
  · intro c _
    simp [rust, softSpec]
    grind

def labeledFn (fm : FloatModel F) := callFn { fm } "Self" isLabeledSoftNsfw
@[rust] theorem labeled_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    labeledFn fm [.val c.enc] s = .ok (.bool !softSpec c) s := by
  simp [labeledFn, rust, isLabeledSoftNsfw, softSpec]
  grind

theorem newUserSoftNsfw_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("is_labeled_soft_nsfw_out_of_network", labeledFn fm)])
      newUserSoftNsfwFilter q cs = .some (keeps softSpec cs) := by
  simp [runFilter, rust, newUserSoftNsfwFilter]
  rw [partition_eq fm cs softSpec]
  · simp [rust]
  · intro c _; simp [rust]

/-! ### `OONRetweetReplyFilter` and `ForYou.passesKind` -/

def phoenixHome (c : Cand F) : Bool :=
  c.served_type == .some "ServedType::ForYouPhoenixRetrieval" ||
  c.served_type == .some "ServedType::ForYouPhoenixRetrievalCold"

def phoenixFn (fm : FloatModel F) := callFn { fm } "Self" isPhoenixHomeRetrieval
@[rust] theorem phoenix_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    phoenixFn fm [.val c.enc] s = .ok (.bool (phoenixHome c)) s := by
  simp [phoenixFn, rust, isPhoenixHomeRetrieval, phoenixHome]
  cases c.served_type with
  | none => simp [rust]
  | some t =>
    simp [rust, ctorV]
    by_cases h : t = "ServedType::ForYouPhoenixRetrieval"
    · subst h; simp [rust]
    · by_cases h' : t = "ServedType::ForYouPhoenixRetrievalCold"
      · subst h'; simp [rust]
      · simp [rust, h, h']

/-- The post context of the hand-written model. An unknown network counts as
followed, because the source compares with `Some(false)`. -/
def Cand.ctx (c : Cand F) : ForYou.Context where
  follows := c.in_network != .some false
  reply := c.in_reply_to_tweet_id.isSome
  repost := c.retweeted_tweet_id.isSome

/-- The existing hand-written rule is exactly the pinned Rust filter. -/
theorem oonRetweetReply_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F))
    (allow rootOnly : Bool)
    (ha : assoc "EnablePhoenixOonReplies" q.params = .some (.bool allow))
    (hr : assoc "PhoenixOonRepliesRootOnly" q.params = .some (.bool rootOnly)) :
    runFilter (pctx fm [("is_phoenix_home_retrieval", phoenixFn fm)])
      oonRetweetReplyFilter q cs =
    .some (keeps (fun c => ForYou.passesKind c.ctx (!c.ancestors.isEmpty) allow
      (phoenixHome c) rootOnly
      (c.conversation_id.isSome && c.in_reply_to_tweet_id == c.conversation_id)) cs) := by
  simp [runFilter, rust, oonRetweetReplyFilter, ha, hr]
  rw [partition_eq fm cs (fun c => ForYou.passesKind c.ctx (!c.ancestors.isEmpty) allow
      (phoenixHome c) rootOnly
      (c.conversation_id.isSome && c.in_reply_to_tweet_id == c.conversation_id))]
  · simp [rust]
  · intro c _
    simp [rust, ForYou.passesKind, Cand.ctx]
    grind

/-! ### Hash-set filters -/

@[rust] theorem contains_u64 (fm : FloatModel F) (xs : List Nat) (n : Nat) :
    containsV fm (xs.map u64) (u64 n) = xs.contains n :=
  contains_map fm u64 (eqTrue_u64 fm) xs n
@[rust] theorem contains_i64 (fm : FloatModel F) (xs : List Int) (n : Int) :
    containsV fm (xs.map i64V) (i64V n) = xs.contains n :=
  contains_map fm i64V (eqTrue_int fm .i64) xs n

/-- Comparing keys of one type is defined, so the evaluator's guard passes. -/
@[rust] theorem keysOk_u64 (fm : FloatModel F) (xs : List Nat) (n : Nat) :
    keysOk fm (xs.map u64) (u64 n) = true :=
  keysOk_map fm u64 (by intro a b; simp [u64, rust]) xs n
@[rust] theorem keysOk_i64 (fm : FloatModel F) (xs : List Int) (n : Int) :
    keysOk fm (xs.map i64V) (i64V n) = true :=
  keysOk_map fm i64V (by intro a b; simp [i64V, rust]) xs n
@[rust] theorem isRef_i64V (n : Int) : isRef (i64V n : Val F) = false := rfl

@[rust] theorem rd_i64 (fm : FloatModel F) (s : Env F) (n : Int) :
    rd fm s (i64V n) = .some (i64V n) := rfl

/-- `x as i64` and `x as u64` on identifiers. -/
def asI64 (n : Nat) : Int := wrap .i64 n
def asU64 (n : Int) : Nat := (n % 2^64).toNat

@[rust] theorem cast_i64 (fm : FloatModel F) (n : Nat) :
    castV fm "i64" (u64 n) = .some (i64V (asI64 n)) := by
  simp [castV, u64, intTyOf, i64V, asI64]
@[rust] theorem cast_u64 (fm : FloatModel F) (n : Int) :
    castV fm "u64" (i64V n) = .some (u64 (asU64 n)) := by
  simp only [castV, u64, intTyOf, i64V, asU64, wrap, IntTy.lo, IntTy.hi]
  simp
  omega

/-- Identifiers below `2^63` survive both casts. -/
theorem asU64_id (n : Nat) (h : n < 2^63) : asU64 (n : Int) = n := by
  simp only [asU64]; omega
theorem asI64_id (n : Nat) (h : n < 2^63) : asI64 n = n := by
  simp only [asI64, wrap, IntTy.lo, IntTy.hi]
  rw [show ((2:Int)^63 - -2^63) = 18446744073709551616 by decide]
  omega

theorem subscription_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) subscriptionFilter q cs = .some (keeps (fun c =>
      c.subscription_author_id.all (q.subscribed_user_ids.map asU64).contains) cs) := by
  simp [runFilter, rust, subscriptionFilter]
  rw [mapF_eq _ i64V asU64 u64]
  · simp only [Res.lazy, bind_ok]
    simp [rust]
    rw [partition_eq fm cs (fun c =>
      c.subscription_author_id.all (q.subscribed_user_ids.map asU64).contains)]
    · simp [rust]
    · intro c _
      simp [rust]
      cases c.subscription_author_id with
      | none => simp [rust]
      | some a =>
        have h := contains_u64 fm (q.subscribed_user_ids.map asU64) a
        have hk := keysOk_u64 fm (q.subscribed_user_ids.map asU64) a
        rw [List.map_map] at h hk
        simp [rust, h, hk]
  · intro x _; simp [rust]

theorem socialgraph_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) socialgraphFilter q cs = .some (keeps (fun c =>
      !(q.muted_user_ids.contains (asI64 c.author_id) ||
        q.blocked_user_ids.contains (asI64 c.author_id) ||
        c.author_blocks_viewer.getD false || c.quoted_author_blocks_viewer.getD false ||
        c.quoted_user_id.any (fun u => q.blocked_user_ids.contains (asI64 u)) ||
        c.retweeted_user_id.any (fun u => q.blocked_user_ids.contains (asI64 u)))) cs) := by
  simp [runFilter, rust, socialgraphFilter]
  rw [partition_eq fm cs (fun c =>
      !(q.muted_user_ids.contains (asI64 c.author_id) ||
        q.blocked_user_ids.contains (asI64 c.author_id) ||
        c.author_blocks_viewer.getD false || c.quoted_author_blocks_viewer.getD false ||
        c.quoted_user_id.any (fun u => q.blocked_user_ids.contains (asI64 u)) ||
        c.retweeted_user_id.any (fun u => q.blocked_user_ids.contains (asI64 u))))]
  · simp [rust]
  · intro c _
    cases hq : c.quoted_user_id <;> cases hr : c.retweeted_user_id <;>
      simp [rust, hq, hr] <;> grind

/-- The post, its repost source and its parent. -/
def related (c : Cand F) : List Nat :=
  c.tweet_id :: (c.retweeted_tweet_id.toList ++ c.in_reply_to_tweet_id.toList)

def relatedFn (fm : FloatModel F) := callFn { fm } "Self" relatedPostIdsIter
@[rust] theorem related_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    relatedFn fm [.val c.enc] s = .ok (.list ((related c).map u64)) s := by
  simp [relatedFn, rust, relatedPostIdsIter, related]

theorem served_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("related_post_ids_iter", relatedFn fm)]) servedFilter q cs =
      .some (keeps (fun c => !(related c).any q.served_ids.contains) cs) := by
  simp [runFilter, rust, servedFilter]
  rw [partition_eq fm cs (fun c => !(related c).any q.served_ids.contains)]
  · simp [rust]
  · intro c _
    simp [rust]
    rw [anyF_eq _ u64 q.served_ids.contains]
    · simp [rust]
    · intro x _; simp [rust]

theorem seenBackup_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("related_post_ids_iter", relatedFn fm)]) seenBackupFilter q cs =
      .some (keeps (fun c => !(related c).any q.impressed_post_ids.contains) cs) := by
  simp [runFilter, rust, seenBackupFilter]
  cases h : q.impressed_post_ids with
  | nil =>
    have hp : (fun c : Cand F => !(related c).any ([] : List Nat).contains) = fun _ => true := by
      funext c; simp
    rw [hp]
    simp [rust, keeps, List.filter_eq_self.mpr]
  | cons a l =>
    rw [← h]
    simp [rust, h]
    rw [partition_eq fm cs (fun c => !(related c).any q.impressed_post_ids.contains)]
    · simp [rust, h]
    · intro c _
      simp [rust]
      rw [anyF_eq _ u64 q.impressed_post_ids.contains]
      · simp [rust]
      · intro x _
        have := contains_u64 fm q.impressed_post_ids x
        have hk := keysOk_u64 fm q.impressed_post_ids x
        simp [rust, h] at this hk ⊢
        simp [this, hk, rust]

/-! ### Size limit and age -/

theorem resultSize_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) (n : Nat)
    (hn : assoc "PhoenixScoresResultSize" q.params = .some (.int .u32 n)) (h : n < 2^32) :
    runFilter (pctx fm) resultSizeFilter q cs = .some (.struct "FilterResult"
      [("kept", .list ((cs.take n).map Cand.enc)),
       ("removed", .list ((cs.drop n).map Cand.enc))]) := by
  have hw : wrap .usize (n : Int) = n := by simp only [wrap, IntTy.lo, IntTy.hi]; omega
  simp only [runFilter]
  by_cases hl : cs.length < n
  · have h1 : ¬ n ≤ cs.length := by omega
    simp [rust, resultSizeFilter, hn, hw, hl,
      List.take_of_length_le (Nat.le_of_lt hl), List.drop_eq_nil_of_le (Nat.le_of_lt hl)]
    exact List.take_of_length_le (by simp)
  · have h1 : n ≤ cs.length := by omega
    simp [rust, resultSizeFilter, hn, hw, hl, h1]

/-- What `AgeFilter` obtains from outside: a clock, the creation time encoded in
an identifier, and `SystemTime::duration_since(..).ok()`. Times and durations
are whole numbers of nanoseconds. These are assumptions, not translated code. -/
def ageCtx (fm : FloatModel F) (now : Nat) (created : Nat → Option Nat) : Ctx F :=
  { pctx fm [("SystemTime::now", fun _ s => .ok (.int .u128 now) s),
      ("time_from_id_opt", fun as s => match as with
        | [.val (.int .u64 n)] => .ok (optV (fun t => .int .u128 (t : Nat)) (created n.toNat)) s
        | _ => .stuck "time_from_id_opt")] with
    meths := [("duration_since", false, fun as s => match as with
        | [.val (.int _ a), .val (.int _ b)] =>
          .ok (if b ≤ a then .some (.int .u128 (a - b)) else .none) s
        | _ => .stuck "duration_since"),
      ("ok", false, fun as s => match as with
        | [.val v] => .ok v s
        | _ => .stuck "ok")] }

theorem age_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) (now maxAge : Nat)
    (created : Nat → Option Nat) :
    run (ageCtx fm now created) ageFilter
      [.struct "AgeFilter" [("max_age", .int .u128 maxAge)], q.enc, .list (cs.map Cand.enc)] =
    .some (keeps (fun c => (created c.tweet_id).any fun t =>
      decide (t ≤ now ∧ now - t ≤ maxAge)) cs) := by
  simp [ageCtx, rust, ageFilter]
  rw [partition_eq fm cs (fun c => (created c.tweet_id).any fun t =>
      decide (t ≤ now ∧ now - t ≤ maxAge))]
  · simp [rust]
  · intro c _
    cases hc : created c.tweet_id with
    | none => simp [rust, u64, hc]
    | some t =>
      by_cases ht : t ≤ now
      · simp [rust, u64, hc, ht]; omega
      · simp [rust, u64, hc, ht]

end Bridge
