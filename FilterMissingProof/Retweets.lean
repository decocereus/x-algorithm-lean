import FilterMissingProof.SourceRetweets
import FilterMissingProof.Common

/-!
# `FollowingRetweetDeduplicationFilter`

It keeps every post that is not a repost. It then goes through the reposts in order, and keeps one if neither its own ID nor that of its original was there before.

**Missing data.** A post is a repost if it has a repost ID. If that ID is missing, the post counts as no repost and is kept (`no_repost_id_kept`), also if another post of the
list is the same original.
-/
namespace FilterMissing
open Bridge
variable {F : Type}

/-- The IDs seen so far, and those of the posts to keep. -/
abbrev Ids := List Nat × List Nat
def nativeStep (t : Ids) (c : Cand F) : Ids := (addNew t.1 c.tweet_id, addNew t.2 c.tweet_id)
def repostStep (t : Ids) (c : Cand F) : Ids :=
  if t.1.contains c.tweet_id || t.1.contains (c.retweeted_tweet_id.getD 0) then t
  else (addNew (addNew t.1 c.tweet_id) (c.retweeted_tweet_id.getD 0), addNew t.2 c.tweet_id)

def reposts (cs : List (Cand F)) : List (Cand F) := cs.filter (·.retweeted_tweet_id.isSome)
def natives (cs : List (Cand F)) : List (Cand F) := cs.filter fun c => !c.retweeted_tweet_id.isSome
def keptIds (cs : List (Cand F)) : List Nat := ((reposts cs).foldl repostStep ((natives cs).foldl nativeStep ([], []))).2

/-- `len` on a set as well. The capacity that the text makes of it changes nothing. -/
def lenFn : List (Arg F) → Env F → Res F (Val F) := fun as s => match as with
  | [.val (.list vs)] => .ok (.int .usize vs.length) s
  | [.val (.set vs)] => .ok (.int .usize vs.length) s
  | _ => .stuck "len"
def retweetCtx (fm : FloatModel F) : Ctx F := { pctx fm with meths := [("len", false, lenFn)] }

theorem insertAll_u64 (fm : FloatModel F) (ns xs : List Nat) : insertAll fm (xs.map u64) (ns.map u64) = (ns.foldl addNew xs).map u64 := by
  induction ns generalizing xs with
  | nil => rfl
  | cons n ns ih =>
    have e : (if xs.contains n then xs.map u64 else xs.map u64 ++ [u64 n] : List (Val F)) = (addNew xs n).map u64 := by unfold addNew; split <;> simp
    simp only [List.map_cons, insertAll, contains_u64, List.foldl_cons, e, ih]

theorem extend_two (fm : FloatModel F) (pl : Option (Place F)) (xs : List Nat) (a b : Nat) (s : Env F) :
    MM.extend fm pl (.set (xs.map u64)) [.val (.list [u64 a, u64 b])] s = .ok (.set ((addNew (addNew xs a) b).map u64), .unit) s := by
  have h := insertAll_u64 fm [a, b] xs
  have k : ∀ n, keysOk fm (xs.map u64 ++ [u64 a, u64 b]) (u64 n) = true := fun n => by
    have := keysOk_u64 fm (xs ++ [a, b]) n
    rwa [List.map_append] at this
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at h
  simp only [MM.extend, iterOf, Option.bind_some, List.all_cons, List.all_nil, k, Bool.and_true, ite_true, h, need]

/-! The variables of the function, after the two sets are made and after the two lists are made. -/

def idsEnv (q : Query F) (cs : List (Cand F)) (t : Ids) : Env F :=
  [("kept_ids", .set (t.2.map u64)), ("seen_tweet_ids", .set (t.1.map u64)), ("native_tweets", .list ((natives cs).map Cand.enc)),
   ("retweets", .list ((reposts cs).map Cand.enc)), ("candidates", .list (cs.map Cand.enc)), ("_query", q.enc), ("self", .ctor "Self" [])]
def outEnv (q : Query F) (cs : List (Cand F)) (t : Ids) (o : List (Cand F) × List (Cand F)) : Env F :=
  [("removed", .list (o.2.map Cand.enc)), ("kept", .list (o.1.map Cand.enc))] ++ idsEnv q cs t
def outStep (ids : List Nat) (o : List (Cand F) × List (Cand F)) (c : Cand F) : List (Cand F) × List (Cand F) :=
  if ids.contains c.tweet_id then (o.1 ++ [c], o.2) else (o.1, o.2 ++ [c])

theorem outStep_fold (ids : List Nat) (cs ks rs : List (Cand F)) :
    cs.foldl (outStep ids) (ks, rs) = (ks ++ cs.filter (ids.contains ·.tweet_id), rs ++ cs.filter fun c => !ids.contains c.tweet_id) := by
  induction cs generalizing ks rs with
  | nil => simp
  | cons c cs ih => cases h : ids.contains c.tweet_id <;> simp only [List.foldl_cons, outStep, h, ih, List.filter_cons] <;> simp

/-- **`FollowingRetweetDeduplicationFilter::filter`**, for all posts. -/
theorem followingRetweets_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (retweetCtx fm) Src.followingRetweetFilter q cs = .some (keeps (fun c => (keptIds cs).contains c.tweet_id) cs) := by
  simp [runFilter, retweetCtx, rust, Src.followingRetweetFilter]
  rw [splitF_eq _ Cand.enc (·.retweeted_tweet_id.isSome)]
  · simp [rust, lenFn]
    rw [forLoop_from (e := Cand.enc) (st := idsEnv q cs) (step := nativeStep) (Inv := fun _ _ => True) (t := ([], []))]
    · simp [rust, idsEnv]
      rw [forLoop_from (e := Cand.enc) (st := idsEnv q cs) (step := repostStep) (Inv := fun _ l => ∀ c ∈ l, c.retweeted_tweet_id.isSome = true)
        (t := (natives cs).foldl nativeStep ([], []))]
      · simp [rust, idsEnv, lenFn]
        rw [forLoop_from (e := Cand.enc) (st := outEnv q cs ((reposts cs).foldl repostStep ((natives cs).foldl nativeStep ([], [])))) (step := outStep (keptIds cs))
          (Inv := fun _ _ => True) (t := ([], []))]
        · simp [rust, outEnv, idsEnv, outStep_fold, keeps]
        · simp [outEnv, idsEnv, natives, reposts]
        · rintro ⟨ks, rs⟩ c l _
          refine ⟨.inl ⟨.unit, ?_⟩, trivial⟩
          have h := keysOk_u64 fm (keptIds cs) c.tweet_id
          by_cases k : c.tweet_id ∈ keptIds cs
          · simp only [keptIds] at h k ⊢
            simp [rust, outEnv, idsEnv, outStep, h, k]
          · simp only [keptIds] at h k ⊢
            simp [rust, outEnv, idsEnv, outStep, h, k]
        · trivial
      · simp [idsEnv, natives, reposts]
      · rintro ⟨a, b⟩ c l inv
        have some' := inv c (by simp)
        refine ⟨?_, fun d hd => inv d (List.mem_cons_of_mem _ hd)⟩
        cases r : c.retweeted_tweet_id with
        | none => simp [r] at some'
        | some o =>
          have any2 : ∀ (f : Fun F) (s : Env F), (∀ n ∈ [c.tweet_id, o], f [u64 n] s = .ok (.bool (a.contains n)) s) →
              anyF f [u64 c.tweet_id, u64 o] s = .ok (.bool (a.contains c.tweet_id || a.contains o)) s := fun f s h => by
            have := anyF_eq f u64 a.contains s [c.tweet_id, o] h
            simpa only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false] using this
          cases k : a.contains c.tweet_id || a.contains o with
          | true =>
            have st : repostStep (a, b) c = (a, b) := by simp only [repostStep, r, Option.getD_some, k, ite_true]
            refine .inr ?_
            rw [st]
            simp [rust, idsEnv, r]
            rw [any2]
            · simp only [k]
              simp [rust]
            · intro n _
              simp [rust]
          | false =>
            have st : repostStep (a, b) c = (addNew (addNew a c.tweet_id) o, addNew b c.tweet_id) := by
              simp only [repostStep, r, Option.getD_some, k, Bool.false_eq_true, ite_false]
            refine .inl ⟨.unit, ?_⟩
            rw [st]
            simp [rust, idsEnv, r]
            rw [any2]
            · simp only [k]
              simp [rust, extend_two]
            · intro n _
              simp [rust]
      · intro c hc
        simp only [List.mem_filter] at hc
        exact hc.2
    · simp [idsEnv, natives, reposts]
    · rintro ⟨a, b⟩ c l _
      exact ⟨.inl ⟨.unit, by simp [rust, idsEnv, nativeStep]⟩, trivial⟩
    · trivial
  · intro c _
    simp [rust]

/-! ## Missing data -/

theorem addNew_mono (xs : List Nat) (n m : Nat) (h : xs.contains m = true) : (addNew xs n).contains m = true := by rw [addNew_contains, h]; rfl

theorem repost_mono (cs : List (Cand F)) (t : Ids) (n : Nat) (h : t.2.contains n = true) : (cs.foldl repostStep t).2.contains n = true := by
  induction cs generalizing t with
  | nil => exact h
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    unfold repostStep
    split
    · exact h
    · exact addNew_mono _ _ _ h

theorem native_mono (cs : List (Cand F)) (t : Ids) (n : Nat) (h : t.2.contains n = true) : (cs.foldl nativeStep t).2.contains n = true := by
  induction cs generalizing t with
  | nil => exact h
  | cons c cs ih => exact ih _ (addNew_mono _ _ _ h)

theorem native_kept (cs : List (Cand F)) (t : Ids) (c : Cand F) (h : c ∈ cs) : (cs.foldl nativeStep t).2.contains c.tweet_id = true := by
  induction cs generalizing t with
  | nil => simp at h
  | cons d cs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · refine native_mono cs _ _ ?_
      show (addNew t.2 c.tweet_id).contains c.tweet_id = true
      rw [addNew_contains]
      simp
    · exact ih _ h

/-- **Kept without a repost ID**, whatever the other posts are. A repost whose ID is missing is not compared with its original. -/
theorem no_repost_id_kept (cs : List (Cand F)) (c : Cand F) (hc : c ∈ cs) (h : c.retweeted_tweet_id = .none) : (keptIds cs).contains c.tweet_id = true :=
  repost_mono _ _ _ (native_kept _ _ c (List.mem_filter.mpr ⟨hc, by simp [h]⟩))

end FilterMissing
