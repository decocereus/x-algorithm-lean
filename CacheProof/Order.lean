import CacheProof.Back

/-!
What the time, the order of the writes and the key decide. And which published functions write `in_network`.
-/
namespace CacheProof
open ForYou.SideEffects (Reach State ttlMs)
open HydrationProof.Published HydrationProof.Fields
open Hydration (spares)
variable {C : Type}

/-! ## Time -/

/-- **An entry that is not there gives no posts.** -/
theorem nothing_there {V : View C} {S : State String Nat} {o : Outside C} (now : Honest S o) {q : Asked} (none_ : ForYou.SideEffects.get S.log (o.key q.keyOf) S.now = none) :
    ∀ f, found V o q ≠ .ok (some f) := by
  intro f h
  unfold found at h
  split at h
  · cases h
  · cases h
  · next b r =>
    split at h
    · cases h
    · next ne =>
      obtain ⟨e, g, _⟩ := now _ _ r ne
      rw [none_] at g; cases g

/-- **180 seconds after the last write that landed nothing is left**, however often the entry was read. Until the next write each request without an entry takes
the other sources. -/
theorem expired {V : View C} {usable : Bytes → Bool} {make : Nat → String → Bytes → Prop} {S T : State String Nat} (past : Reach usable make S) (same : T.log = S.log)
    (late : S.now + ttlMs ≤ T.now) {o : Outside C} (now : Honest T o) (q : Asked) : ∀ f, found V o q ≠ .ok (some f) :=
  nothing_there now (ForYou.SideEffects.reads_do_not_renew past same late _)

/-- The limit is exact: at 179,999 ms after the write the entry is there, and at 180,000 ms it is not. -/
theorem last_moment (k : String) (b : Bytes) (landed : Nat) : ForYou.SideEffects.get [(landed, ⟨k, 0, b⟩)] k (landed + 179999) = some (⟨k, 0, b⟩ : ForYou.SideEffects.Slot String Nat) ∧
    ForYou.SideEffects.get [(landed, (⟨k, 0, b⟩ : ForYou.SideEffects.Slot String Nat))] k (landed + 180000) = none := by
  refine ⟨ForYou.SideEffects.read_your_write [] ⟨k, 0, b⟩ landed _ (by unfold ttlMs; omega), ?_⟩
  unfold ForYou.SideEffects.get
  rw [List.find?_cons_of_pos (by simp), Option.bind_some, ite_eq_right (by unfold ttlMs; omega)]

/-- **The 180 seconds do not limit how old the lists of an entry are.** A request that read its lists at 0 ms and whose write landed `delay` ms later is still used
179,999 ms after that, whatever `delay` is. The text waits for the answer, for compression and for Redis without a limit of its own. -/
theorem list_age {usable : Bytes → Bool} {make : Nat → String → Bytes → Prop} {k : String} {b : Bytes} (m : make 0 k b) (delay : Nat) :
    ∃ S : State String Nat, Reach usable make S ∧ S.now = delay + 179999 ∧ ForYou.SideEffects.get S.log k S.now = some ⟨k, 0, b⟩ := by
  have s1 := Reach.step (.start (usable := usable) (make := make)) (.miss _ m)
  have s2 := (s1.step (.wait _ delay)).step (.commit _ [] [] ⟨k, 0, b⟩ rfl)
  exact ⟨_, s2.step (.wait _ 179999), by simp, ForYou.SideEffects.read_your_write [] ⟨k, 0, b⟩ (0 + delay) _ (by show 0 + delay + 179999 < 0 + delay + ttlMs; unfold ttlMs; omega)⟩

/-! ## Two requests at once -/

/-- **The older request can win.** Two requests of the same key run at once. One read its lists at 0 ms and one at 20 ms, and the write of the first lands last. Then
every read for 180 seconds from there gives the bytes of the older one. No version is compared: the text sends a plain `SET`. -/
theorem older_wins {usable : Bytes → Bool} {make : Nat → String → Bytes → Prop} {k : String} {old new : Bytes} (m : make 0 k old) (n : make 20 k new) :
    ∃ S : State String Nat, Reach usable make S ∧ S.now = 40 ∧ S.log = [(40, ⟨k, 0, old⟩), (30, ⟨k, 20, new⟩)] ∧
      ∀ now, now < 40 + ttlMs → ForYou.SideEffects.get S.log k now = some ⟨k, 0, old⟩ := by
  have s1 := Reach.step (.start (usable := usable) (make := make)) (.miss _ m)
  have s2 := (s1.step (.wait _ 20)).step (.miss _ n)
  have s3 := (s2.step (.wait _ 10)).step (.commit _ [] [⟨k, 0, old⟩] ⟨k, 20, new⟩ rfl)
  exact ⟨_, (s3.step (.wait _ 10)).step (.commit _ [] [] ⟨k, 0, old⟩ rfl), rfl, rfl, fun now l => ForYou.SideEffects.read_your_write _ ⟨k, 0, old⟩ 40 now l⟩

/-! ## The key -/

/-- **The reader cannot tell whose entry it is.** Two queries with one key get the same answer, if they agree in the two switches. An entry has no field for the
viewer that the text compares. So if `cached_posts_key`, which is not published, gave two viewers one key, one would get the posts of the other. -/
theorem same_key {V : View C} {o : Outside C} {q r : Asked} (k : o.key q.keyOf = o.key r.keyOf) (c : q.critic = r.critic) (s : q.rescore = r.rescore) :
    found V o q = found V o r := by
  unfold found criticRead
  rw [k, c, s]

/-! ## Who writes the marker -/

/-- **Only `InNetworkCandidateHydrator` writes `in_network`**, of all published `update`, `merge` and `apply` functions. -/
theorem one_marker :
    (updates ++ merges).filter (fun f => !spares ["in_network"] (updateWrites f)) = [inNetworkMerge] ∧
    (applies ++ otherApplies).filter (fun f => !spares ["in_network"] (applyWrites f)) = [inNetworkApply] ∧
    ∀ k ∈ WiringProof.phoenix.post, k.type ≠ "InNetworkCandidateHydrator" := by decide +kernel

end CacheProof
