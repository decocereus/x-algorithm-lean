import SharedTimelineProof.Path
import ReplyContext

/-!
The user ids in the timeline, traced to the replies that Thunder sent.

`Sourced` holds what `ReplyProof.Pair.Told` says about the run of Phoenix behind a feed. Here it is written out for each post of
the feed, as a rule that says when its entry has accounts and which ones (`accounts`, `account_replied`).
-/
namespace SharedTimeline
open ServerProof (V Query History wrap64)
open WiringProof PathProof
open OutputProof (Outside facesIn facesOf usersOf pageOf entryV Row Placed)
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair Light repliesOf eligible slotsBefore othersOf)
open StageProof (Trace)
open ForYou

attribute [local irreducible] ServerProof.wrap64

variable {A : Type}

/-- **The rule for one post.** `got` are the posts that Thunder gave in this run, `picked` the candidates that Phoenix's
selector picked, and `c` the one in place `i`.

With the hydrator on, a candidate without a parent ID gets the first three, by id, of the accounts that replied to it, without its author and those
whom the viewer blocked or muted. At least `min` such accounts must have replied, and fewer than `max` posts before it may have met
these conditions. All other posts get none. With the hydrator off, each keeps what it was picked with. -/
def ruled {Q C : Type} (P : Pair Q C) (q : Q) (got : Option (List Light)) (picked : List C) (i : Nat) (c : C) : List Int :=
  let ex := (P.asked q).excluded
  let rs := repliesOf (got.getD [])
  let min := Max.max (P.min q) 0
  if P.reads q then
    if eligible min ex rs (P.seen c) ∧ (slotsBefore min ex rs (picked.map P.seen) i : Int) < Max.max (P.max q) 0 then (othersOf ex rs (P.seen c)).take 3 else []
  else P.shown c

/-- The facepile for a list of ids. An empty list gives no facepile at all. -/
def named (ids : List Int) : Option (List Int) := if ids = [] then none else some (ids.map fun n => wrap64 n.toNat)

/-- **What Thunder gave `ThunderSource` in this run.** `before` are the calls of the run until its sources were joined, and `ran` those
of the join. With cached posts Thunder was not asked. Else `got` is its answer after `past`, a moment of this very join. After an
error, or without a channel, `got` is `none`. -/
def Got {Q C : Type} (P : Pair Q C) (q : Q) (before ran : Trace Q C Built) (got : Option (List Light)) : Prop :=
  if (P.asked q).cached then got = none else ∃ past, before <+: past ∧ past <+: before ++ ran ∧ got = P.got past q

theorem told_ruled {Q C : Type} {P : Pair Q C} {q : Q} {before ran mid : Trace Q C Built} {rs : List (Option (List C))} {picked selected : List C}
    {got : Option (List Light)} (T : P.Told q before ran mid rs picked selected got) (new : P.start q = none) :
    Got P q before ran got ∧ ∀ c ∈ selected, ∃ (i : Nat) (c₀ : C), picked[i]? = some c₀ ∧ P.seen c = P.seen c₀ ∧ P.shown c = ruled P q got picked i c₀ := by
  constructor
  · have src := T.source
    unfold Got
    split
    · next h => rw [ite_eq_left h] at src; exact src.1
    · next h => rw [ite_eq_right h] at src; obtain ⟨past, a, b, e, -⟩ := src; exact ⟨past, a, b, e⟩
  · intro c m
    obtain ⟨i, c₀, hi, same, sh⟩ := T.posts c m
    refine ⟨i, c₀, hi, same, ?_⟩
    have left : (Pair.leave (P.start q) got).getD [] = repliesOf (got.getD []) := by
      rw [new]; cases got <;> rfl
    unfold ruled
    cases on : P.reads q with
    | false => rw [on] at sh; exact Option.some.inj sh
    | true =>
      rw [on, ite_eq_left rfl, left, Pair.expected, ReplyContext.face_list, List.getElem?_map, hi] at sh
      exact Option.some.inj sh

/-- `ReplyProof.Timeline` for the Phoenix of `s`: the calls `t` of the run begin with `before ++ ran ++ mid`. Then the late hydrators got
the candidates `picked`, which the selector had just picked. -/
def Ordered {X : Type} (s : Live X) (h : History X Built) (q : Query X) (t before ran mid : Trace (Query X) X Built) (rs : List (Option (List X)))
    (picked : List X) (r : Delivery.Result (Query X) X) : Prop :=
  ReplyProof.Timeline (s.inner h).on phoenix (s.innerRun h).leaves (s.innerRun h).fetches (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched
    (s.innerRun h).dropped q t before ran mid rs picked r

/-- **The run of Phoenix behind the posts of a feed, and what is on each of them.** There are no posts, or there is one run with
the calls `t` and the answer `r`. Thunder gave `got` during the join of that run (`Got`), and its selector picked `picked` (`Ordered`).
Then each post of the feed is made of a candidate that `r` selected, and its accounts are those of `ruled`. The candidate had been in
place `i` of `picked`, before the late hydrators and filters. -/
def Accounts (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (h : History (Held A) Built) (q : Query (Held A)) (f : ServerProof.Feed (Held A)) : Prop :=
  (∀ i ∈ f.items, ∀ p, i.item ≠ .post p) ∨
  ∃ u t r before ran mid rs picked got, let h' := Site.asked (h ++ u) q; let P := pairOf U (K h')
    (liveLinked U s).PhoenixDid h' q t r ∧ Ordered (liveLinked U s) h' q t before ran mid rs picked r ∧ Got P r.query before ran got ∧
    ∀ x ∈ f.items, ∀ p, x.item = .post p → ∃ c ∈ r.selected, ∃ frame i c₀,
      p = { madeOf U s r.query c with supplementaryFrame := frame } ∧ picked[i]? = some c₀ ∧ P.seen c = P.seen c₀ ∧
      usersOf p = named (ruled P r.query got picked i c₀)

theorem accounts {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : ServerProof.Feed (Held A)}
    (S : Sourced U K s h q f) : Accounts U K s h q f := by
  rcases S with a | ⟨u, t, r, user, did, start, ⟨before, ran, mid, rs, picked, got, order, T⟩, posts⟩
  · exact .inl a
  · obtain ⟨g, all⟩ := told_ruled T start
    refine .inr ⟨u, t, r, before, ran, mid, rs, picked, got, did, order, g, fun x mx p hx => ?_⟩
    obtain ⟨c, mc, frame, e⟩ := posts x mx p hx
    obtain ⟨i, c₀, hi, same, sh⟩ := all c mc
    refine ⟨c, mc, frame, i, c₀, e, hi, same, ?_⟩
    rw [e, users_of_made U (K (Site.asked (h ++ u) q)), sh]
    rfl

/-- **An account in the timeline replied to that post.** With the hydrator on, each account under an entry is the author of a post
that Thunder gave in this run and that replies to the post of the entry. Its candidate has no parent ID. There are at most three. The
number in the timeline is the `i64` that Thunder sent. -/
theorem account_replied {U : Rest A} {K : Knobs A} {q : Query (Held A)} {got : Option (List Light)} {picked : List (Held A)} {i : Nat} {c : Held A} {us : List Int}
    (on : (pairOf U K).reads q = true) (e : named (ruled (pairOf U K) q got picked i c) = some us) :
    us ≠ [] ∧ us.length ≤ 3 ∧ (U.reads.candidate c).inReplyToTweetId = none ∧
    ∀ a ∈ us, ∃ ps, got = some ps ∧ ∃ p ∈ ps, ∃ target, p.replyTo = some target ∧ ReplyProof.u64 target = (U.reads.candidate c).tweetId ∧
      ReplyProof.u64 p.author ∉ (askedIn q).excluded ∧ ReplyProof.u64 p.author ≠ (U.reads.candidate c).authorId ∧
      wrap64 (ReplyProof.u64 p.author).toNat = a ∧ (-2 ^ 63 ≤ p.author ∧ p.author < 2 ^ 63 → a = p.author) := by
  unfold named at e
  split at e
  · cases e
  · next ne =>
    injection e with e
    subst e
    unfold ruled at ne ⊢
    simp only [on, ite_true] at ne ⊢
    split at ne
    · next el =>
      rw [ite_eq_left el]
      refine ⟨fun h => ne (List.map_eq_nil_iff.1 h), by rw [List.length_map, List.length_take]; omega, ?_, fun a ma => ?_⟩
      · have root := el.1
        rw [pair_seen] at root
        simp only [eligible, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.map_eq_none_iff] at root
        exact root.1
      · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ma
        obtain ⟨out, other, r, mr, rfl, rt⟩ := ReplyProof.mem_others.mp (List.mem_of_mem_take mx)
        obtain ⟨p, mp, e⟩ := List.mem_filterMap.mp mr
        obtain ⟨target, ht, e⟩ := Option.map_eq_some_iff.1 e
        subst e
        rw [pair_seen] at other rt
        cases got with
        | none => cases mp
        | some ps => exact ⟨ps, rfl, p, mp, target, ht, rt, out, other, rfl, fun w => same_account w⟩
    · exact absurd rfl ne

/-- **No accounts.** With the hydrator on, nobody is named if Thunder gave no posts in this run, whatever a cached post had. -/
theorem none_replied {U : Rest A} {K : Knobs A} {q : Query (Held A)} {picked : List (Held A)} {i : Nat} {c : Held A}
    (on : (pairOf U K).reads q = true) : named (ruled (pairOf U K) q none picked i c) = none := by
  cases e : named (ruled (pairOf U K) q none picked i c) with
  | none => rfl
  | some us =>
    obtain ⟨ne, -, -, all⟩ := account_replied on e
    cases us with
    | nil => exact absurd rfl ne
    | cons a us => obtain ⟨_, h, -⟩ := all a (List.mem_cons_self ..); cases h

/-- **No accounts at the published limit.** `FollowingRepliedUsersFacepileMaxPosts` is 0 by default. Then the hydrator names nobody, also
if its switch is on. -/
theorem none_allowed {U : Rest A} {K : Knobs A} {q : Query (Held A)} {got : Option (List Light)} {picked : List (Held A)} {i : Nat} {c : Held A}
    (on : (pairOf U K).reads q = true) (most : (K.max q).toInt ≤ 0) : named (ruled (pairOf U K) q got picked i c) = none := by
  have zero : Max.max ((pairOf U K).max q) 0 = 0 := Int.max_eq_right most
  unfold ruled
  simp only [on, ite_true, zero]
  rw [ite_eq_right fun h => absurd h.2 (by omega)]
  rfl

/-- **The entry of a post in the timeline `T`.** It has the ID that `Entry.renderPost` gives the post, and it shows the posts and
accounts of `facesOf`: each post of a conversation with the same accounts. -/
def Entered (S : ServerProof.Services (Held A) Built) (q : Query (Held A)) (T : V (Held A)) (p : Entry.Post) : Prop :=
  ∃ (orders entries acts : List (V (Held A))) (id : String) (sort : Int) (content : V (Held A)),
    T = Outside.responseV (pageOf q.requestType) orders entries acts ∧ entryV id sort content ∈ entries ∧
    id = (Entry.renderPost .home (OutputProof.askedOf S q).nonce p).id ∧ facesIn content = facesOf p

theorem Laid.entered {U : Rest A} {S : ServerProof.Services (Held A) Built} {O : Outside (Held A)} {q : Query (Held A)} {f : ServerProof.Feed (Held A)} {T : V (Held A)}
    (L : Laid U S O q f T) {x : ServerProof.FeedItem (Held A)} (m : x ∈ f.items) {p : Entry.Post} (hx : x.item = .post p) : Entered S q T p := by
  obtain ⟨orders, acts, top, bottom, rows, e, own, -, -⟩ := L.laid
  obtain ⟨w, mw, id, faces⟩ := own_row own (List.mem_map_of_mem m) (p := p) (by obtain ⟨n, i⟩ := x; cases hx; rfl)
  exact ⟨orders, _, acts, w.id, w.sort, w.content, e, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mw)), id, faces⟩

end SharedTimeline
