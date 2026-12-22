import Bridge.Filters2
import Bridge.Ints

/-! Filters whose loops carry state: replies, topic authors and conversations. -/
namespace Bridge
open Src
variable {F : Type}

/-- `forLoop_inv` for bodies that may end in `continue`. -/
theorem forLoop_inv' {α σ} (f : Val F → Env F → Res F (Val F)) (e : α → Val F) (st : σ → Env F)
    (step : σ → α → σ) (Inv : σ → List α → Prop)
    (h : ∀ t a l, Inv t (a :: l) → ((∃ v, f (e a) (st t) = .ok v (st (step t a))) ∨
      f (e a) (st t) = .cont (st (step t a))) ∧ Inv (step t a) l)
    (l : List α) (t : σ) (hi : Inv t l) :
    forLoop f (l.map e) (st t) = .ok .unit (st (l.foldl step t)) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    have ⟨h1, h2⟩ := h t a l hi
    rcases h1 with ⟨v, h1⟩ | h1 <;>
    · simp only [List.map_cons, forLoop, h1, List.foldl_cons]
      exact ih _ h2

/-- A set as a list without repeats, in insertion order. -/
def addNew (xs : List Nat) (n : Nat) : List Nat := if xs.contains n then xs else xs ++ [n]

@[rust high] theorem insert_u64 (fm : FloatModel F) (pl : Option (Place F)) (xs : List Nat) (n : Nat)
    (s : Env F) : MM.insert fm pl (.set (xs.map u64)) [.val (u64 n)] s =
      .ok (.set ((addNew xs n).map u64), .bool !xs.contains n) s := by
  simp only [MM.insert, contains_u64, addNew]
  cases xs.contains n <;> simp

theorem addNew_contains (xs : List Nat) (n u : Nat) :
    (addNew xs n).contains u = (xs.contains u || u == n) := by
  unfold addNew
  split
  · next h =>
    by_cases hu : u = n
    · subst hu; simp_all
    · simp [hu]
  · by_cases hu : u = n <;> simp [hu]

/-! ### Reply chains -/

/-- A reply stays unless the first ancestor by someone else is by a user outside
`allowed`. Posts without author or ancestor data stay. -/
def chainOk (allowed : Nat → Bool) (c : Cand F) : Bool :=
  !c.in_reply_to_tweet_id.isSome || c.ancestor_users.isEmpty || c.author_id == 0 ||
    (c.ancestor_users.find? (· != c.author_id)).all allowed

def shouldKeepFn (fm : FloatModel F) := callFn { fm } "Self" shouldKeep

theorem shouldKeep_eq (fm : FloatModel F) (c : Cand F) (us : List Nat) (s : Env F) :
    shouldKeepFn fm [.val c.enc, .val (.set (us.map u64))] s =
      .ok (.bool (chainOk us.contains c)) s := by
  have hc : ((c.in_reply_to_tweet_id = none ∨ c.ancestor_users = []) ∨ c.author_id = 0) ↔
      (!c.in_reply_to_tweet_id.isSome || c.ancestor_users.isEmpty || c.author_id == 0) = true := by
    simp
  simp [shouldKeepFn, rust, shouldKeep]
  unfold chainOk
  by_cases h : (c.in_reply_to_tweet_id = none ∨ c.ancestor_users = []) ∨ c.author_id = 0
  · rw [hc.mp h, ite_eq_left h]
    simp [rust]
  · rw [Bool.eq_false_iff.mpr ((not_congr hc).mp h)]
    rw [ite_eq_right h, Bool.false_or]
    simp [rust]
    rw [findF_eq _ u64 (· != c.author_id)]
    · cases c.ancestor_users.find? (· != c.author_id) <;> simp [rust]
    · intro x _; simp [rust, bne]

/-- `allowed` is the viewer and everyone they follow. -/
theorem selfReplyChain_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("should_keep", shouldKeepFn fm)]) selfReplyChainFilter q cs =
      .some (keeps (chainOk fun u =>
        (q.followed_user_ids.map asU64).contains u || u == q.user_id) cs) := by
  simp only [← addNew_contains]
  generalize hw : addNew (q.followed_user_ids.map asU64) q.user_id = ws
  simp [runFilter, rust, selfReplyChainFilter]
  rw [mapF_eq _ i64V asU64 u64]
  · generalize q.followed_user_ids.map asU64 = us at hw ⊢
    simp only [Res.lazy, bind_ok]
    have hk := keysOk_u64 fm us q.user_id
    simp [rust, hk, hw]
    rw [splitF_eq _ Cand.enc (chainOk ws.contains)]
    · simp only [keeps]; rfl
    · intro c _
      simp [rust, shouldKeep_eq]
  · intro x _; simp [rust]

/-! ### Popular-topic posts: one per author -/

/-- Kept, removed and the authors seen so far. -/
def topicStep (t : List (Cand F) × List (Cand F) × List Nat) (c : Cand F) :
    List (Cand F) × List (Cand F) × List Nat :=
  if c.served_type != .some "ServedType::ForYouPopularTopics" || c.author_id == 0 then
    (t.1 ++ [c], t.2.1, t.2.2)
  else if t.2.2.contains c.author_id then (t.1, t.2.1 ++ [c], t.2.2)
  else (t.1 ++ [c], t.2.1, t.2.2 ++ [c.author_id])

@[rust] theorem valEq_ctorV (fm : FloatModel F) (a b : String) :
    valEq fm (ctorV a) (.ctor b []) = .some (a == b) := by
  simp [ctorV, valEq]; rfl

def topicEnv (q : Query F) (cs : List (Cand F))
    (t : List (Cand F) × List (Cand F) × List Nat) : Env F :=
  [("removed", .list (t.2.1.map Cand.enc)), ("kept", .list (t.1.map Cand.enc)),
   ("seen_authors", .set (t.2.2.map u64)), ("candidates", .list (cs.map Cand.enc)),
   ("_query", q.enc), ("self", .ctor "Self" [])]

theorem topicsAuthor_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) topicsAuthorDedupFilter q cs =
      let t := cs.foldl topicStep ([], [], [])
      .some (.struct "FilterResult"
        [("kept", .list (t.1.map Cand.enc)), ("removed", .list (t.2.1.map Cand.enc))]) := by
  simp [runFilter, rust, topicsAuthorDedupFilter]
  rw [show [("removed", .list []), ("kept", .list []), ("seen_authors", .set []),
      ("candidates", .list (cs.map Cand.enc)), ("_query", q.enc), ("self", .ctor "Self" [])] =
      topicEnv q cs ([], [], []) from rfl,
    forLoop_inv' (st := topicEnv q cs) (step := topicStep) (Inv := fun _ _ => True)]
  · simp [rust, topicEnv]
  · rintro ⟨ks, rs, us⟩ c l _
    refine ⟨?_, trivial⟩
    simp only [topicStep]
    by_cases h : c.served_type = .some "ServedType::ForYouPopularTopics"
    · by_cases h0 : c.author_id = 0
      · simp [rust, topicEnv, h, h0]
      · have hk := keysOk_u64 fm us c.author_id
        by_cases hu : c.author_id ∈ us
        · simp [rust, topicEnv, h, h0, hk, hu, addNew]
        · simp [rust, topicEnv, h, h0, hk, hu, addNew]
    · simp [rust, topicEnv, h]
  · trivial

/-! ### One post per conversation -/

/-- The oldest known ancestor, else the reposted post, else the post. -/
def convo (c : Cand F) : Nat :=
  c.ancestors.min?.getD (c.retweeted_tweet_id.getD c.tweet_id)

def originalFn (fm : FloatModel F) := callFn { fm } "PostCandidate" getOriginalTweetId
@[rust] theorem original_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    originalFn fm [.val c.enc] s = .ok (u64 (c.retweeted_tweet_id.getD c.tweet_id)) s := by
  cases h : c.retweeted_tweet_id <;> simp [originalFn, rust, getOriginalTweetId, h]

theorem minInt_u64 (xs : List Nat) : minInt (xs.map (u64 (F := F))) =
    .some (xs.min?.map fun n => (.u64, (n : Int))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, u64] at ih ⊢
    simp only [minInt, ih, Option.map_some, List.min?_cons]
    cases xs.min? with
    | none => simp
    | some m => simp [Option.elim]; omega

def convoFn (fm : FloatModel F) :=
  callFn { fm, meths := [("get_original_tweet_id", false, originalFn fm)] } "Self" getConversationId
@[rust] theorem convo_eq (fm : FloatModel F) (c : Cand F) (s : Env F) :
    convoFn fm [.val c.enc] s = .ok (u64 (convo c)) s := by
  have hm := minInt_u64 (F := F) c.ancestors
  cases h : c.ancestors.min? <;>
    simp [convoFn, rust, getConversationId, convo, h, hm, u64]

def scoreOf (fm : FloatModel F) (c : Cand F) : F := c.score.getD (fm.lit 0 1)

/-- `kept` and `removed` after one more post. A later post wins only with a
strictly higher score, and then takes the earlier one's place. -/
def convoStep (fm : FloatModel F) (t : List (Cand F) × List (Cand F)) (c : Cand F) :
    List (Cand F) × List (Cand F) :=
  match t.1.findIdx? (convo · == convo c) with
  | .none => (t.1 ++ [c], t.2)
  | .some i => match t.1[i]? with
    | .none => t
    | .some old => if fm.lt (scoreOf fm old) (scoreOf fm c) then (t.1.set i c, t.2 ++ [old])
        else (t.1, t.2 ++ [c])

/-- The map from conversation to position and score, read off the kept posts. -/
def ent (fm : FloatModel F) : Nat → List (Cand F) → List (Val F × Val F)
  | _, [] => []
  | n, c :: cs => (u64 (convo c), .tup [usz n, .flt (scoreOf fm c)]) :: ent fm (n + 1) cs

theorem ent_append (fm : FloatModel F) (n : Nat) (cs : List (Cand F)) (c : Cand F) :
    ent fm n (cs ++ [c]) =
      ent fm n cs ++ [(u64 (convo c), .tup [usz (n + cs.length), .flt (scoreOf fm c)])] := by
  induction cs generalizing n with
  | nil => rfl
  | cons x cs ih => simp [ent, ih, Nat.add_assoc, Nat.add_comm 1]

theorem ent_keys (fm : FloatModel F) (n : Nat) (cs : List (Cand F)) :
    (ent fm n cs).map (·.1) = (cs.map convo).map u64 := by
  induction cs generalizing n with
  | nil => rfl
  | cons x cs ih => simp [ent, ih]

theorem ent_none (fm : FloatModel F) (k n : Nat) (cs : List (Cand F))
    (h : cs.findIdx? (convo · == k) = .none) : lookupKey fm (u64 k) (ent fm n cs) = .none := by
  induction cs generalizing n with
  | nil => rfl
  | cons x cs ih =>
    simp only [List.findIdx?_cons] at h
    by_cases hk : convo x = k
    · simp [hk] at h
    · simp [hk] at h
      simp [ent, lookupKey, eqTrue_u64, hk]
      exact ih _ (by simpa using h)

theorem ent_some (fm : FloatModel F) (k n i : Nat) (cs : List (Cand F)) (old : Cand F)
    (h : cs.findIdx? (convo · == k) = .some i) (ho : cs[i]? = .some old) :
    lookupKey fm (u64 k) (ent fm n cs) = .some (.tup [usz (n + i), .flt (scoreOf fm old)]) ∧
      ∀ c, convo c = k → setKey fm (u64 k) (.tup [usz (n + i), .flt (scoreOf fm c)]) (ent fm n cs) =
        .some (ent fm n (cs.set i c)) := by
  induction cs generalizing n i with
  | nil => simp at h
  | cons x cs ih =>
    simp only [List.findIdx?_cons] at h
    by_cases hk : convo x = k
    · simp [hk] at h
      subst h
      simp at ho
      subst ho
      simp [ent, lookupKey, setKey, eqTrue_u64, hk]
      exact fun c hc => by rw [hc]
    · simp only [beq_iff_eq, hk, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := ih (n + 1) j hj (by simpa using ho)
      rw [Nat.add_assoc, Nat.add_comm 1] at this
      simp [ent, lookupKey, setKey, eqTrue_u64, hk]
      exact ⟨this.1, fun c hc => by simp [this.2 c hc]⟩

@[rust] theorem getD_optFlt (fm : FloatModel F) (a : Option F) (d : F) (s : Env F) :
    M.unwrapOr fm (optV .flt a) [.val (.flt d)] s = .ok (.flt (a.getD d)) s := by
  cases a <;> rfl

def convoEnv (fm : FloatModel F) (q : Query F) (cs : List (Cand F))
    (t : List (Cand F) × List (Cand F)) : Env F :=
  [("best_per_convo", .map (ent fm 0 t.1)), ("removed", .list (t.2.map Cand.enc)),
   ("kept", .list (t.1.map Cand.enc)), ("candidates", .list (cs.map Cand.enc)),
   ("_query", q.enc), ("self", .ctor "Self" [])]

theorem dedupConversation_source (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("get_conversation_id", convoFn fm)]) dedupConversationFilter q cs =
      let t := cs.foldl (convoStep fm) ([], [])
      .some (.struct "FilterResult"
        [("kept", .list (t.1.map Cand.enc)), ("removed", .list (t.2.map Cand.enc))]) := by
  simp [runFilter, rust, dedupConversationFilter]
  rw [show [("best_per_convo", .map []), ("removed", .list []), ("kept", .list []),
      ("candidates", .list (cs.map Cand.enc)), ("_query", q.enc), ("self", .ctor "Self" [])] =
      convoEnv fm q cs ([], []) from rfl,
    forLoop_inv' (st := convoEnv fm q cs) (step := convoStep fm) (Inv := fun _ _ => True)]
  · simp [rust, convoEnv]
  · rintro ⟨ks, rs⟩ c l _
    refine ⟨.inl ?_, trivial⟩
    have hk := keysOk_u64 fm (ks.map convo) (convo c)
    rw [← ent_keys fm 0] at hk
    simp only [convoStep]
    cases h : ks.findIdx? (convo · == convo c) with
    | none =>
      have hl := ent_none fm _ 0 ks h
      simp [rust, convoEnv, hk, hl, ent_append, scoreOf]
    | some i =>
      have hi : i < ks.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
      have ho := List.getElem?_eq_getElem hi
      obtain ⟨hl, hs⟩ := ent_some fm _ 0 i ks _ h ho
      replace hs := hs c rfl
      have hr : List.range 2 = [0, 1] := rfl
      simp only [Nat.zero_add, scoreOf] at hl hs
      simp only [ho, scoreOf]
      by_cases hc : fm.lt (ks[i].score.getD (fm.lit 0 1)) (c.score.getD (fm.lit 0 1)) = true
      · simp [rust, convoEnv, hk, hl, hs, hc, hi, hr]
      · simp [rust, convoEnv, hk, hl, hc, hr]
  · trivial

/-- `ForYou.uniqueConvos` on candidates: the first post of each conversation. -/
def firstConvos : List (Cand F) → List (Cand F)
  | [] => []
  | c :: cs => c :: (firstConvos cs).filter fun d => convo d != convo c

theorem firstConvos_posts (f : Cand F → ForYou.Post) (h : ∀ c, (f c).conversation = convo c)
    (cs : List (Cand F)) : (firstConvos cs).map f = ForYou.uniqueConvos (cs.map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [firstConvos, ForYou.uniqueConvos, List.map_cons, ← ih, List.filter_map]
    congr 2
    exact List.filter_congr fun d _ => by simp [h]

theorem convo_fold (fm : FloatModel F) (cs ks rs : List (Cand F))
    (hk : ∀ a ∈ ks, ∀ c ∈ cs, fm.lt (scoreOf fm a) (scoreOf fm c) = false)
    (hs : cs.Pairwise fun a c => fm.lt (scoreOf fm a) (scoreOf fm c) = false) :
    (cs.foldl (convoStep fm) (ks, rs)).1 =
      ks ++ (firstConvos cs).filter fun c => ks.all fun a => convo a != convo c := by
  induction cs generalizing ks rs with
  | nil => simp [firstConvos]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hs
    have hk' : ∀ a ∈ ks, ∀ d ∈ cs, fm.lt (scoreOf fm a) (scoreOf fm d) = false :=
      fun a ha d hd => hk a ha d (List.mem_cons_of_mem _ hd)
    simp only [List.foldl_cons, convoStep, firstConvos]
    cases h : ks.findIdx? (convo · == convo c) with
    | none =>
      have hn : ks.all (fun a => convo a != convo c) = true := by
        simpa [List.findIdx?_eq_none_iff] using h
      simp only
      rw [ih _ _ _ hs.2]
      · simp only [List.filter_cons, hn, ite_true, List.append_assoc, List.singleton_append,
          List.filter_filter]
        congr 2
        refine List.filter_congr fun d _ => ?_
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun e => b e.symm⟩, fun ⟨a, b⟩ => ⟨a, fun e => b e.symm⟩⟩
      · intro a ha d hd
        rcases List.mem_append.mp ha with ha | ha
        · exact hk' a ha d hd
        · rw [List.mem_singleton.mp ha]; exact hs.1 d hd
    | some i =>
      have ⟨hi, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
      simp only [beq_iff_eq] at he
      simp only [List.getElem?_eq_getElem hi, hk _ (List.getElem_mem hi) c (by simp),
        Bool.false_eq_true, ite_false]
      rw [ih _ _ hk' hs.2]
      have hn : ks.all (fun a => convo a != convo c) = false := by
        rw [← Bool.not_eq_true, List.all_eq_true]
        exact fun hall => by simpa [he] using hall _ (List.getElem_mem hi)
      simp only [List.filter_cons, hn, Bool.false_eq_true, ite_false, List.filter_filter]
      congr 1
      refine List.filter_congr fun d _ => ?_
      cases hd : ks.all fun a => convo a != convo d
      · rfl
      · have := List.all_eq_true.mp hd _ (List.getElem_mem hi)
        simp only [he, bne_iff_ne, ne_eq] at this
        have : convo d ≠ convo c := fun e => this e.symm
        simp [this]

/-- When no later post scores strictly higher, as after the selector sorts by
score, the filter keeps the first post of each conversation. -/
theorem dedupConversation_first (fm : FloatModel F) (q : Query F) (cs : List (Cand F))
    (hs : cs.Pairwise fun a c => fm.lt (scoreOf fm a) (scoreOf fm c) = false) :
    ∃ removed, runFilter (pctx fm [("get_conversation_id", convoFn fm)])
      dedupConversationFilter q cs = .some (.struct "FilterResult"
        [("kept", .list ((firstConvos cs).map Cand.enc)), ("removed", removed)]) := by
  have h := convo_fold fm cs [] [] (by simp) hs
  rw [List.nil_append, List.filter_eq_self.mpr (by simp)] at h
  exact ⟨_, by rw [dedupConversation_source, ← h]⟩

end Bridge
