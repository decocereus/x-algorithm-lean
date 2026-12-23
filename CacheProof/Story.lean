import CacheProof.Met

/-!
The two runs of a case as one history: the first one writes, its write lands, and the later one asks less than 180 seconds after that.

`Story` says what is needed of the two runs, and the kernel checks it in `CacheProof/Runs.lean` for each case. The rest is proved here for
every case: the assumptions of `ids_from` and `mark_from` hold.
-/
namespace CacheProof.Example
open StageProof (Trace sourceCall)
open PathProof ServerProof HandlerProof WiringProof RouteProof
open ForYou
open ForYou.SideEffects (Reach State ttlMs)
open ReplyProof (Pair)
open NetworkProof (KeyOf)

/-- `prepared`, for the four values that it uses of a server. -/
def preparedBy (W : Works (Query X) X) (qs : Trace (Query X) X Built → Built → HydrationProof.QueryComp (Query X))
    (part : Trace (Query X) X Built → Built → Hydration.Part (Query X) X) (r : PathProof.Run (Query X) X) (q : Query X) :=
  (((phoenix.leaves W.flag r.leaves).sourced (phoenix.fetches r.fetches)).hydrated (phoenix.crew qs part r.sched r.dropped)).stages.prepare q []

variable {c : Case} {b : Bytes}

/-- The first request does not see the entry. -/
theorem first_alone (c : Case) (e : Bytes) : runOf c e [] = runOf c [] [] := by
  have i : (server c e).inner [] = (server c []).inner [] := by show inner c e [] = inner c [] []; rfl
  have q : (server c e).innerQuery [] = (server c []).innerQuery [] := rfl
  have p : (server c e).innerPart [] = (server c []).innerPart [] := rfl
  have r : (server c e).innerRun [] = (server c []).innerRun [] := rfl
  have : prepared c e [] (ask 5) = prepared c [] [] (ask 5) := by
    show preparedBy ((server c e).inner []) ((server c e).innerQuery []) ((server c e).innerPart []) ((server c e).innerRun []) (ask 5) = _
    rw [i, q, p, r]; rfl
  unfold runOf
  rw [this]

/-- The first request does not depend on how many followers there are later. -/
theorem first_same (c : Case) (n : Option Int) : first { c with later := n } = first c := by
  let d := { c with later := n }
  have i : (server d []).inner [] = (server c []).inner [] := by show inner d [] [] = inner c [] []; rfl
  have q : (server d []).innerQuery [] = (server c []).innerQuery [] := rfl
  have p : (server d []).innerPart [] = (server c []).innerPart [] := rfl
  have r : (server d []).innerRun [] = (server c []).innerRun [] := rfl
  have : prepared d [] [] (ask 5) = prepared c [] [] (ask 5) := by
    show preparedBy ((server d []).inner []) ((server d []).innerQuery []) ((server d []).innerPart []) ((server d []).innerRun []) (ask 5) = _
    rw [i, q, p, r]; rfl
  show (runOf d [] []).map _ = _
  unfold first runOf
  rw [this]

def viewer5 : KeyOf := ⟨5, [], false, false⟩

/-- **The two runs of a case**: `y` stores the bytes `b`, and `x` comes later and finds them. -/
structure Story (c : Case) (b : Bytes) (x y : Run X) : Prop where
  earlier : runOf c b [] = some y
  later : runOf c b after = some x
  fresh : isCached y.r.query = false
  key : NetworkProof.keyOf y.r.query = viewer5
  stored : bytesOf y.r = b

theorem story {u : Bool} {seen : List (Nat × List Nat × Option Bool)} (f : first c = some (false, viewer5, b)) (l : later c b = some (u, seen)) :
    ∃ x y, Story c b x y ∧ isCached x.r.query = u ∧ x.r.selected.map Item.seen = seen := by
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.mp f
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.mp l
  injection ey with e1 e2
  injection e2 with e2 e3
  injection ex with e4 e5
  exact ⟨x, y, ⟨(first_alone c b).trans hy, hx, e1, e2, e3⟩, e4, e5⟩

theorem began {e : Bytes} {h : History X Built} {x : Run X} (is : runOf c e h = some x) : x.h = h ∧ x.q = ask 5 := by
  unfold runOf at is
  split at is
  · injection is with is; subst is; exact ⟨rfl, rfl⟩
  · cases is

theorem flag_of {q : Query X} {v : Bool} (t : ∃ b, q.hidden.hasCachedPosts = .bool b) (e : isCached q = v) : q.hidden.hasCachedPosts = .bool v := by
  obtain ⟨w, hw⟩ := t
  unfold isCached at e
  rw [hw] at e ⊢
  exact congrArg _ e

/-- One request ran before, and it read the lists at the time 0. -/
def only (y : Run X) (t : Nat) (r : Run X) : Prop := t = 0 ∧ r = y

variable {x y : Run X}

theorem setup (S : Story c b x y) : Setup (cache b) (server c b) (pair c) (only y) key where
  sound := (sound c b).1
  cached := cached c b
  joined := (sound c b).2
  fresh := fresh c b
  ended t r h := h.2 ▸ ended S.earlier
  typed t r h := h.2 ▸ typed (ended S.earlier)
  writes_key _ _ _ := rfl
  reads_key _ _ _ := rfl
  apart _ _ _ on := by cases on

/-- Redis with one entry that landed. -/
def redisAt (landed now : Nat) (b : Bytes) : State String Nat := ⟨now, [(landed, ⟨key viewer5, 0, b⟩)], []⟩

/-- **The text of the side effect of `y` sent this entry.** -/
theorem sets (S : Story c b x y) : ((cache b).job y).Sets view (key viewer5) b := by
  have h := (began S.earlier).1
  refine ⟨rfl, by show usesCache _ = _; unfold usesCache; rw [flag_of (typed (ended S.earlier)) S.fresh], ?_⟩
  rw [write_run]
  have p : payload ((cache b).job y).out (kept view ((cache b).job y).out ((cache b).job y).q ((cache b).job y).selected ((cache b).job y).others) = .ok b :=
    congrArg Except.ok S.stored
  show Cmd.set _ _ _ ∈ (written view ((cache b).job y).out ((cache b).job y).q ((cache b).job y).selected ((cache b).job y).others).sent
  unfold written
  rw [p]
  have k : ((cache b).job y).out.key ((cache b).job y).q.keyOf = key viewer5 := congrArg key S.key
  rw [k]
  exact List.mem_singleton.mpr rfl

theorem past (S : Story c b x y) (usable : Bytes → Bool) {landed now : Nat} (l : landed ≤ now) : (cache b).Past (only y) usable (redisAt landed now b) := by
  have s1 := Reach.step (.start (usable := usable) (make := fun t k b' => ∃ x, only y t x ∧ ((cache b).job x).Sets view k b')) (.miss _ ⟨y, ⟨rfl, rfl⟩, sets S⟩)
  have s2 := ((s1.step (.wait _ landed)).step (.commit _ [] [] _ rfl)).step (.wait _ (now - landed))
  have e : redisAt landed now b = ⟨0 + landed + (now - landed), [(0 + landed, ⟨key viewer5, 0, b⟩)], []⟩ := by
    unfold redisAt; rw [Nat.zero_add, Nat.add_sub_cancel' l]
  unfold Cache.Past
  rw [e]; exact s2

theorem honest (S : Story c b x y) {landed now : Nat} (l : now < landed + ttlMs) (p : Trace (Query X) X Built) :
    Honest (redisAt landed now b) ((cache b).reads x.h p x.q) := by
  intro k b' r n
  rw [(began S.later).1] at r
  change Read.gave (if k = key viewer5 then b else []) = .gave b' at r
  injection r with r
  split at r
  · next e =>
    subst r e
    exact ⟨_, ForYou.SideEffects.read_your_write [] ⟨key viewer5, 0, b⟩ landed now l, rfl⟩
  · exact absurd r.symm n

theorem root_of (i : X) (h : (ReplyProof.seenIn i.post.fields).replyTo = none) : i.post.replyTo = none := by
  obtain ⟨⟨t, a, r, f⟩, s, o, w⟩ := i
  cases r
  · rfl
  · cases h

/-- **`ids_from` for a case**: with the hydrator off in the later request, each user id on one of its posts comes from the first. -/
theorem ids_back (S : Story c b x y) (hit : isCached x.r.query = true) (off : (pair c x.h).reads x.r.query = false) {landed now : Nat} (l : landed ≤ now) (a : now < landed + ttlMs)
    {p : X} (m : p ∈ x.r.selected) {u : Int} (mu : u ∈ (pair c x.h).shown p) :
    (pair c y.h).reads y.r.query = true ∧ p.post.replyTo = none ∧ (∃ o ∈ y.r.selected ++ y.r.nonSelected, (pair c []).shown o = (pair c []).shown p ∧ o.post.tweet = p.post.tweet ∧ ForYou.SideEffects.positive o.score = true) ∧
      ∃ q ∈ network, ∃ target, q.replyTo = some target ∧ ReplyProof.u64 target = (p.post.tweet.toNat : Int) ∧ ReplyProof.u64 q.author = u := by
  have U := setup S
  obtain ⟨t, y', _, _, ⟨rfl, rfl⟩, _, on, _, _, root, ⟨o, mo, eo, po⟩, _, ps, _, g, q, mq, tg, e1, e2, e3⟩ := ids_from U (usable := fun _ => true) (F := fun i => i.post.fields) (fun _ => rfl)
    (fun _ y _ => plain c b y) (ended S.later) (flag_of (typed (ended S.later)) hit) off (early_ c b _ (fun _ _ => rfl) _ _) (keeps c b _ (fun _ _ => rfl) _ _)
    (fun _ _ _ _ => carries _ (fun _ => rfl) _ _) (fun _ => rfl) (fun q _ => ⟨_, past S _ l, honest S a q⟩) m mu
  injection eo with eo ew
  have tw : (o.post.tweet.toNat : Int) = p.post.tweet.toNat := congrArg ReplyProof.Seen.tweet ew
  refine ⟨on, ?_, ⟨o, mo, eo, UInt64.toNat_inj.mp (Int.ofNat_inj.mp tw), po⟩, q, ?_, tg, e1, e2, e3⟩
  · exact root_of p root
  · change some network = some ps at g
    injection g with g
    exact g ▸ mq

/-- With the flag `InNetworkCandidateHydrator` is off, so no early component changes `in_network`. -/
theorem early_net (h : History X Built) {q : Query X} (hb : q.hidden.hasCachedPosts = .bool true) :
    Early ((server c b).inner h).on phoenix ((server c b).innerPart h) idNet q := fun past k m on cs o => by
  have n : ∀ k ∈ phoenix.hydrators, k.type ≠ "FollowingRepliedUsersHydrator" := by decide +kernel
  have i : k.type ≠ "InNetworkCandidateHydrator" := fun t => by
    rw [network_on (reads c h ((server c b).inner h) rfl) hb m t] at on; cases on
  show (((if k.type = _ then _ else _ : Hydration.Part (Query X) X)).comp.apply q cs o).map idNet = _
  rw [ite_eq_right (n k m)]
  exact congrArg _ (idle c b k h q cs o i)

/-- **`mark_from` for a case.** `in_network` of each post of the later request is what the list of the first request says about the author that its source gave, or what
that source gave. The list of the later request does not matter. -/
theorem marks_back (S : Story c b x y) (hit : isCached x.r.query = true) {landed now : Nat} (l : landed ≤ now) (a : now < landed + ttlMs) :
    ∃ lost : Bool, ∀ p ∈ x.r.selected, ∃ o : X, o.post.tweet = p.post.tweet ∧ p.net = if lost then o.net else some (follows view ((cache b).asked y.r.query) o) := by
  obtain ⟨t, y', _, _, ⟨rfl, rfl⟩, _, _, _, lost, _, _, h⟩ := mark_from (setup S) (usable := fun _ => true) (net := Item.net) (id := fun i => i.post.tweet) (fun _ y _ => marks c b y)
    (ended S.later) (flag_of (typed (ended S.later)) hit) (early_net _ (flag_of (typed (ended S.later)) hit)) (keeps c b idNet (fun _ _ => rfl) _ _) (late_net c b _ _)
    (fun _ _ _ _ => carries _ (fun _ => rfl) _ _) (fun _ => rfl) (fun q _ => ⟨_, past S _ l, honest S a q⟩)
  exact ⟨lost, fun p m => let ⟨o, _, e⟩ := h p m; ⟨o, e⟩⟩

end CacheProof.Example
