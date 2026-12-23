import CacheProof.Read

/-!
An entry over time, as bytes.

`SideEffects.Reach` says how the cache of one key-value store changes: requests put writes on the way, a write lands or is lost,
in any order, and what landed is there for 180 seconds. There the entries were lists of posts that somebody assumed. Here an
entry is the bytes in a `SET` that the text of `side_effect` sent, and the reader is the text of `hydrate` on those bytes.
-/
namespace CacheProof
open ForYou.SideEffects (Reach State Slot Log ttlMs answer_origin positive)
variable {C : Type}

/-- **One request that ended**, as the writer sees it: its services, its query and the two lists of `SideEffectInput`. -/
structure Job (C : Type) where
  out : Outside C
  q : Asked
  selected : List C := []
  others : List C := []
  /-- `has_cached_posts` of the query -/
  cached : Bool := false
  /-- `is_prod()` -/
  prod : Bool := true

def Done.sent : Done C → List Cmd
  | .gave _ s | .panicked s | .never s => s
  | .stuck => []

/-- **This request asked Redis to store `b` under `k`.** The side effect was on, and its text sent this `SET`. -/
def Job.Sets (V : View C) (j : Job C) (k : String) (b : Bytes) : Prop :=
  j.prod = true ∧ j.cached = false ∧ .set k b ttl ∈ (run (world V j.out) Src.write [self, input j.q j.selected j.others]).sent

/-- What this request hands over that may be stored. -/
def Job.kept (V : View C) (j : Job C) : List C := CacheProof.kept V j.out j.q j.selected j.others

/-- **The `SET`s of the text.** One has the posts. Another one, for the critic, needs its own switch and has another key. -/
theorem Job.sets {V : View C} {j : Job C} {k : String} {b : Bytes} (h : j.Sets V k b) :
    j.prod = true ∧ j.cached = false ∧
      ((k = j.out.key j.q.keyOf ∧ payload j.out (j.kept V) = .ok b) ∨ (j.q.critic = true ∧ k = criticKey (j.out.key j.q.keyOf))) := by
  obtain ⟨p, c, m⟩ := h
  refine ⟨p, c, ?_⟩
  rw [write_run] at m
  unfold written at m
  change _ ∈ Done.sent (match payload j.out (j.kept V) with | .error e => _ | .ok b => _) at m
  cases e : payload j.out (j.kept V) with
  | error _ => rw [e] at m; cases m
  | ok b' =>
    rw [e] at m
    have one : ∀ {x : Cmd}, x = .set k b ttl → x = .set (j.out.key j.q.keyOf) b' ttl → k = j.out.key j.q.keyOf ∧ Except.ok (ε := String) b' = .ok b := by
      intro x h h'
      rw [h] at h'
      injection h' with a b
      exact ⟨a, by rw [b]⟩
    cases c : criticCmd V j.out j.q (j.selected ++ j.others) with
    | none =>
      simp only [c] at m
      refine .inl ?_
      split at m <;> exact one (List.mem_singleton.mp m).symm rfl
    | some d =>
      simp only [c] at m
      have m : Cmd.set k b ttl = .set (j.out.key j.q.keyOf) b' ttl ∨ Cmd.set k b ttl = d := by
        split at m <;> simpa [Done.sent] using m
      rcases m with m | m
      · exact .inl (one rfl m)
      · unfold criticCmd at c
        split at c
        · next on =>
          injection c with c
          rw [← m] at c
          refine .inr ⟨on, ?_⟩
          split at c
          · injection c with c; exact c.symm
          · cases c
        · cases c

/-- **Redis at one moment** and what a `GET` says: the bytes that are there, or nothing. It may also fail or take too long. -/
def Honest (S : State String Nat) (o : Outside C) : Prop := ∀ k b, o.reads [] k = .gave b → b ≠ [] → ∃ e, ForYou.SideEffects.get S.log k S.now = some e ∧ e.posts = b

/-- The requests before, and what they share: all processes of the release use one function for the key. What that is
has not been published. If the critic is on, its keys must not be keys for posts. -/
structure Shared (key : NetworkProof.KeyOf → String) (ran : Nat → Job C → Prop) : Prop where
  one : ∀ t j, ran t j → j.out.key = key
  apart : ∀ t j, ran t j → j.q.critic = true → ∀ k, key k ≠ criticKey (key j.q.keyOf)

/-- **Where the posts of `hydrate` come from.** Whatever happened in Redis before: if the text of `hydrate` gives posts, one
earlier request sent these bytes under this key. It had no usable cache of its own. The write landed less than 180 seconds
before the read. Nothing is said about how long that request took until then. -/
theorem entry_origin {V : View C} {key : NetworkProof.KeyOf → String} {ran : Nat → Job C → Prop} (shared : Shared key ran) {usable : Bytes → Bool}
    {S : State String Nat} (past : Reach usable (fun t k b => ∃ j, ran t j ∧ j.Sets V k b) S) {o : Outside C} (now : Honest S o) (same : o.key = key)
    {q : Asked} {f : Found C} (h : found V o q = .ok (some f)) :
    ∃ t j landed b json cs, ran t j ∧ j.prod = true ∧ j.cached = false ∧ key j.q.keyOf = key q.keyOf ∧
      t ≤ landed ∧ landed ≤ S.now ∧ S.now < landed + ttlMs ∧
      payload j.out (j.kept V) = .ok b ∧ o.unzip b = .ok json ∧ o.decode json = .ok cs ∧ f.posts = opened V q.rescore cs ∧
      f.use = decide (500 ≤ (normal V f.posts).length) := by
  unfold found at h
  cases r : o.reads [] (o.key q.keyOf) with
  | silent => rw [r] at h; cases h
  | failed e => rw [r] at h; cases h
  | gave b =>
    simp only [r] at h
    split at h
    · cases h
    · next ne =>
      cases u : o.unzip b with
      | error e => rw [u] at h; cases h
      | ok json =>
        cases d : o.decode json with
        | error e => simp only [u, d] at h; cases h
        | ok cs =>
          simp only [u, d] at h
          injection h with h
          injection h with h
          subst h
          obtain ⟨e, g, rfl⟩ := now _ _ r ne
          obtain ⟨ek, ⟨j, rj, sets⟩, landed, a, b', c⟩ := answer_origin past g
          obtain ⟨p, fresh, w⟩ := Job.sets sets
          have k := shared.one _ _ rj
          rcases w with ⟨kk, w⟩ | ⟨on, kk⟩
          · rw [k, same] at kk
            exact ⟨_, j, landed, _, json, cs, rj, p, fresh, kk.symm, a, b', c, w, u, d, rfl, rfl⟩
          · rw [k, same] at kk
            exact absurd kk (shared.apart _ _ rj on _)

/-- `has_cached_posts` of an answer of `hydrate`, by the posts in it. -/
theorem found_use {V : View C} {o : Outside C} {q : Asked} {f : Found C} (h : found V o q = .ok (some f)) : f.use = decide (500 ≤ (normal V f.posts).length) := by
  unfold found at h
  cases r : o.reads [] (o.key q.keyOf) with
  | silent => rw [r] at h; cases h
  | failed e => rw [r] at h; cases h
  | gave b =>
    simp only [r] at h
    split at h
    · cases h
    · cases u : o.unzip b with
      | error e => rw [u] at h; cases h
      | ok json =>
        cases d : o.decode json with
        | error e => simp only [u, d] at h; cases h
        | ok cs =>
          simp only [u, d] at h
          injection h with h
          injection h with h
          subst h; rfl

/-! ## The posts themselves -/

/-- **What survives JSON and zstd**, as `id` of a post. The two libraries are not in the release. Asked is only this: if the bytes that
one request made can be read by another one, the posts have the same `id`, in the same order. -/
def Carries {I : Type} (id : C → I) (a b : Outside C) : Prop :=
  ∀ cs bytes json ds, payload a cs = .ok bytes → b.unzip bytes = .ok json → b.decode json = .ok ds → ds.map id = cs.map id

theorem opened_id {I : Type} {id : C → I} {V : View C} (u : ∀ c, id (V.unscored c) = id c) (b : Bool) (cs : List C) : (opened V b cs).map id = cs.map id := by
  unfold opened
  split
  · rw [List.map_map]; exact List.map_congr_left fun c _ => u c
  · rfl

/-- **Each cached post was handed over by one earlier request**, with a positive weighted score there. `selected` and
`non_selected` count alike. -/
theorem post_origin {V : View C} {key : NetworkProof.KeyOf → String} {ran : Nat → Job C → Prop} (shared : Shared key ran) {usable : Bytes → Bool}
    {S : State String Nat} (past : Reach usable (fun t k b => ∃ j, ran t j ∧ j.Sets V k b) S) {o : Outside C} (now : Honest S o) (same : o.key = key)
    {I : Type} {id : C → I} (carries : ∀ t j, ran t j → Carries id j.out o) (u : ∀ c, id (V.unscored c) = id c)
    {q : Asked} {f : Found C} (h : found V o q = .ok (some f)) :
    ∃ t j landed, ran t j ∧ j.prod = true ∧ j.cached = false ∧ key j.q.keyOf = key q.keyOf ∧ t ≤ landed ∧ landed ≤ S.now ∧ S.now < landed + ttlMs ∧
      f.posts.map id = (j.kept V).map id ∧ ∀ p ∈ f.posts, ∃ c ∈ j.selected ++ j.others, id c = id p ∧ positive (V.score c) = true := by
  obtain ⟨t, j, landed, b, json, cs, rj, p, fresh, k, a, b', c, w, un, d, e, -⟩ := entry_origin shared past now same h
  have ids : f.posts.map id = (j.kept V).map id := by rw [e, opened_id u, carries t j rj _ _ _ _ w un d]
  refine ⟨t, j, landed, rj, p, fresh, k, a, b', c, ids, fun p m => ?_⟩
  obtain ⟨c, mc, ec⟩ := List.mem_map.mp (ids ▸ List.mem_map_of_mem m)
  have := ForYou.SideEffects.toCache_mem mc
  exact ⟨c, this.1, ec, this.2⟩

theorem normal_count {I : Type} {id : C → I} {V : View C} (only : I → Bool) (eo : ∀ c, V.only c = only (id c)) {xs ys : List C} (e : xs.map id = ys.map id) :
    (normal V xs).length = ys.countP (!V.only ·) := by
  have go : ∀ zs : List C, zs.countP (!V.only ·) = (zs.map id).countP (!only ·) := fun zs => by
    rw [List.countP_map]; exact List.countP_congr fun c _ => by simp [eo]
  unfold normal
  rw [← List.countP_eq_length_filter, go, e, ← go]

/-- **When an entry is used.** 500 posts that are not only for the carousel must have been handed over with a positive score by the
one request that wrote it. Its limit `MaxPostsToCache` must be 500 or more. The published default is 750. -/
theorem use_iff {V : View C} {j : Job C} (cap : 500 ≤ j.q.cap) {I : Type} {id : C → I} (only : I → Bool) (eo : ∀ c, V.only c = only (id c))
    {ps : List C} (e : ps.map id = (j.kept V).map id) :
    decide (500 ≤ (normal V ps).length) = true ↔ 500 ≤ (j.selected ++ j.others).countP fun c => positive (V.score c) && !V.only c := by
  rw [normal_count only eo e, decide_eq_true_iff]
  exact ForYou.SideEffects.usable_iff (writer V j.out j.q) (j.selected ++ j.others) cap

/-- With a smaller limit no entry is ever used, whatever was handed over. -/
theorem small_cap {V : View C} {j : Job C} (cap : j.q.cap < 500) {I : Type} {id : C → I} (only : I → Bool) (eo : ∀ c, V.only c = only (id c))
    {ps : List C} (e : ps.map id = (j.kept V).map id) : decide (500 ≤ (normal V ps).length) = false := by
  rw [normal_count only eo e, decide_eq_false_iff_not]
  have := ForYou.SideEffects.toCache_count (writer V j.out j.q) (j.selected ++ j.others)
  have : (j.kept V).countP (!V.only ·) = min j.q.cap _ := this
  omega

/-! ## Failures -/

/-- **Nothing is used after any failure**: Redis fails or takes 300 ms, there is no entry, or it cannot be unpacked or parsed. -/
theorem failures {V : View C} {o : Outside C} {q : Asked} :
    (o.reads [] (o.key q.keyOf) = .silent → ∃ e, found V o q = .error e) ∧
    (∀ e, o.reads [] (o.key q.keyOf) = .failed e → found V o q = .error e) ∧
    (o.reads [] (o.key q.keyOf) = .gave [] → found V o q = .ok none) ∧
    (∀ b e, b ≠ [] → o.reads [] (o.key q.keyOf) = .gave b → o.unzip b = .error e → found V o q = .error e) ∧
    (∀ b json e, b ≠ [] → o.reads [] (o.key q.keyOf) = .gave b → o.unzip b = .ok json → o.decode json = .error e → found V o q = .error e) := by
  refine ⟨fun h => ⟨_, by unfold found; rw [h]⟩, fun e h => by unfold found; rw [h], fun h => by unfold found; rw [h]; rfl, fun b e n h u => ?_, fun b json e n h u d => ?_⟩
  · unfold found; simp only [h, n, u, ite_false]
  · unfold found; simp only [h, n, u, d, ite_false]

/-- **A write that cannot be packed sends nothing**, so an older entry stays as it was. -/
theorem unpacked_sends_nothing {V : View C} {j : Job C} {e : String} (h : payload j.out (j.kept V) = .error e) :
    run (world V j.out) Src.write [self, input j.q j.selected j.others] = .gave (.err (.str e)) [] := by
  rw [write_run, written, show payload j.out (kept V j.out j.q j.selected j.others) = .error e from h]

end CacheProof
