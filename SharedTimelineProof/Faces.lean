import OutputProof.Whole

/-!
The user ids of a post in the entry that stands for it.

`OutputProof.Outside.showing` reads the posts of an entry and leaves its facepiles out. `facesIn` reads them: for every post
that an entry shows, the accounts under `MUTUAL_REPLIED`. Then `make_urt_timeline` is followed again, from the same texts and with
the same steps, to say which item each entry comes from and which ids are in it (`timeline_faces`).
-/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

attribute [local irreducible] ServerProof.wrap64

variable {X : Type}

/-! ## Reading them -/

/-- The accounts of a facepile of the kind that `convo_marshaller.rs` makes. Any other facepile reads as none. -/
def mutualV (t : V X) : Option (List Int) :=
  match fieldOf "tweet_facepile" t with
  | .some (.some f) => (match fieldOf "display_type" f, fieldOf "user_ids" f with
    | .some (.some (.tag d)), .some us => if d = "TweetFacepileDisplayType::MUTUAL_REPLIED" then some (ints us) else none
    | _, _ => none)
  | _ => none

/-- The same for a `TimelineItem`. -/
def mutualOf (item : V X) : Option (List Int) := ((fieldOf "content" item).bind (inner "TimelineItemContent::Tweet")).bind mutualV

/-- A post in an entry, with its accounts. -/
structure Faced where
  tweet : Int
  users : Option (List Int)
  deriving Repr, DecidableEq

def facedOf (item : V X) : Option Faced := (tweetOf item).map fun t => ⟨t, mutualOf item⟩

/-- Every post that the content of an entry shows, from top to bottom, with its accounts. -/
def facesIn : V X → List Faced
  | .con c v => if c = "TimelineEntryContent::Item" then (facedOf v).toList
    else if c = "TimelineEntryContent::TimelineModule" then (moduleItems v).filterMap facedOf else []
  | _ => []

/-- The accounts in the entry of a post: none at all, or the list, never an empty one. -/
def usersOf (p : Entry.Post) : Option (List Int) :=
  if p.followingRepliedUserIds.isEmpty then none else some (p.followingRepliedUserIds.map fun n => wrap64 n)

/-- **What the entry of a post shows of them.** Each post of a conversation has the ids of the last one. -/
def facesOf (p : Entry.Post) : List Faced := (Entry.moduleIds p).map fun id => ⟨wrap64 id, usersOf p⟩

/-! ## The marshallers -/

def pileV (p : Entry.Post) : V X := if p.followingRepliedUserIds.isEmpty then .none else .some (.struct "TweetFacepile"
  [("user_ids", .list (p.followingRepliedUserIds.map fun n => .int (wrap64 n))), ("display_type", .some (.tag "TweetFacepileDisplayType::MUTUAL_REPLIED"))])

theorem mutual_pile (p : Entry.Post) (t : V X) (h : fieldOf "tweet_facepile" t = .some (pileV p)) : mutualV t = usersOf p := by
  unfold mutualV
  rw [h]
  unfold pileV usersOf
  cases p.followingRepliedUserIds.isEmpty with
  | true => rfl
  | false =>
    show (if _ = _ then some (ints (X := X) (.list (p.followingRepliedUserIds.map fun n => .int (wrap64 n)))) else none) = _
    rw [ints_map]; rfl

namespace Outside
variable (O : Outside X)

/-- `following_replied_facepile` -/
theorem facepile_is (p : Entry.Post) : run (O.file [] []) Src.facepile [.post p] = .ok (pileV p) := by
  unfold Src.facepile pileV
  cases h : p.followingRepliedUserIds with
  | nil => goes [const_file, fieldOf_post, postV, h, List.map_nil, List.isEmpty_nil]
  | cons a as =>
    goes [const_file, fieldOf_post, postV, h, List.map_cons, List.isEmpty_cons]
    rw [← List.map_cons (f := V.nat), each_map _ V.nat (fun n => .int (wrap64 n)) _ (a :: as) (fun n _ => by goes [])]
    goes [const_file]
    rfl

theorem inner_faced (p : Entry.Post) (sort : Int) (fi : V X) (id : Nat) :
    facedOf (O.convoInner p sort (pileV p) fi id) = some ⟨wrap64 id, usersOf p⟩ := by
  unfold facedOf
  rw [inner_tweet, Option.map_some]
  refine congrArg (fun u => some (Faced.mk (wrap64 id) u)) ?_
  unfold convoInner
  by_cases h : id = p.tweetId
  · rw [ite_eq_left h]; exact mutual_pile p _ rfl
  · rw [ite_eq_right h]; exact mutual_pile p _ rfl

theorem convo_faces (p : Entry.Post) (sort : Int) (fi content : V X) (ids : List Nat)
    (inner : moduleItems content = ids.map (O.convoInner p sort (pileV p) fi)) :
    facesIn (.con "TimelineEntryContent::TimelineModule" content) = ids.map fun id => ⟨wrap64 id, usersOf p⟩ := by
  show (moduleItems content).filterMap facedOf = _
  rw [inner]
  exact filterMap_map_some _ _ _ (O.inner_faced p sort fi) ids

/-- The items of a module, as its text built them. -/
theorem convo_inner (p : Entry.Post) (sort : Int) (fi content : V X) (ids : List Nat)
    (items : moduleItems content = (ids.map (O.convoItem p sort (pileV p) fi)).filterMap (fieldOf "item")) :
    moduleItems content = ids.map (O.convoInner p sort (pileV p) fi) := by
  rw [items]
  exact filterMap_map_some (O.convoItem p sort (pileV p) fi) (fieldOf "item") (O.convoInner p sort (pileV p) fi) (fun _ => rfl) ids

/-- As `Makes`, for the accounts. -/
def Faces (r : Ans X) (fs : List Faced) : Prop := ∃ id sort content, r = .ok (entryV id sort content) ∧ facesIn content = fs

set_option hygiene false in
/-- `convo_tail` with the other conclusion. -/
macro "items_tail" : tactic => `(tactic| (
  rw [eachKept_map _ V.nat (fun id => id == p.tweetId || !p.tombstoneAncestorIds.contains id) _ _ (fun id _ => by
    goes [convo_call, among_map .nat (.nat id) (fun a => decide (id = a)) (same_nat id)]
    have same_ : (p.tombstoneAncestorIds.any fun a => decide (id = a)) = p.tombstoneAncestorIds.contains id := by
      rw [Bool.eq_iff_iff]; simp
    rw [same_]
    by_cases h : id = p.tweetId <;> simp [h])]
  goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV]
  rw [each_map _ V.nat (convoItem O p sort (pileV p) (optV id fi)) _ _ (fun id _ => by
    by_cases h : id = p.tweetId
    · goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h, tweet_with, ServerProof.frameV]
      simp only [convoItem, convoInner, ite_true]
      rfl
    · goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h]
      simp only [convoItem, convoInner, h, ite_false])]
  goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV]
  exact ⟨_, _, _, rfl, O.convo_inner p sort _ _ _ rfl⟩))

/-- **`marshal_conversation_module`** gives a module with one item for each of `Entry.moduleIds`. -/
theorem convo_items (p : Entry.Post) (sort : Int) (fi : Option (V X)) :
    ∃ name n content, run O.convoFile Src.marshalConversation [.post p, .int sort, optV id fi] =
        .ok (entryV name n (.con "TimelineEntryContent::TimelineModule" content)) ∧
      moduleItems content = (Entry.moduleIds p).map (O.convoInner p sort (pileV p) (optV id fi)) := by
  have facepile := O.facepile_is p
  unfold Src.marshalConversation
  goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, sort_nats, ← List.map_reverse, List.length_map, List.length_reverse,
    List.getLast?_map, List.getLast?_reverse]
  have ids : Entry.moduleIds p = ((p.ancestors.mergeSort (fun a b => decide (a ≤ b))).head?.toList ++
      (if 1 < (p.ancestors.mergeSort (fun a b => decide (a ≤ b))).length then (p.ancestors.mergeSort (fun a b => decide (a ≤ b))).getLast? else none).toList ++
      [p.tweetId]).filter fun id => id == p.tweetId || !p.tombstoneAncestorIds.contains id := rfl
  rw [ids]
  clear ids
  generalize p.ancestors.mergeSort (fun a b => decide (a ≤ b)) = S
  by_cases h : 1 < S.length
  · have h1 : 1 ≤ S.length := by omega
    goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h, h1, minus, List.length_map, List.length_reverse, Nat.sub_le,
      ← List.map_reverse, ← List.map_take, nats_append, sort_nats, facepile, List.map_cons, List.map_nil, ← List.map_append, picks S h]
    items_tail
  · goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h, nats_append, sort_nats, facepile, List.map_cons, List.map_nil,
      Option.toList_none]
    items_tail

/-- Every post of the module has the ids of the post that it is for. -/
theorem convo_faced (p : Entry.Post) (sort : Int) (fi : Option (V X)) :
    Faces (run O.convoFile Src.marshalConversation [.post p, .int sort, optV id fi]) (facesOf p) := by
  obtain ⟨name, n, content, ran, items⟩ := O.convo_items p sort fi
  exact ⟨name, n, _, ran, O.convo_faces p sort _ content _ items⟩

/-- `marshal_post` makes no facepile, whatever ids the post has. -/
theorem post_faced (p : Entry.Post) (sort : Int) (fi : V X) :
    Faces (run O.postFile Src.marshalPost [.post p, .int sort, fi]) [⟨wrap64 p.tweetId, none⟩] := by
  obtain ⟨id, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f⟩ := p
  cases f <;> exact ⟨_, _, _, rfl, rfl⟩

/-! ### The topic of a post

`tweet_context` can hold a topic or a trend. Only `marshal_post` asks for one. -/

def contextOf (item : V X) : Option (V X) := ((fieldOf "content" item).bind (inner "TimelineItemContent::Tweet")).bind (fieldOf "tweet_context")

/-- The `tweet_context` of each post that an entry shows. -/
def contextsIn : V X → List (V X)
  | .con c v => if c = "TimelineEntryContent::Item" then (contextOf v).toList
    else if c = "TimelineEntryContent::TimelineModule" then (moduleItems v).filterMap contextOf else []
  | _ => []

def Contexts (r : Ans X) (cs : List (V X)) : Prop := ∃ id sort content, r = .ok (entryV id sort content) ∧ contextsIn content = cs

/-- A conversation has no context on any of its posts. -/
theorem convo_contexts (p : Entry.Post) (sort : Int) (fi : Option (V X)) :
    Contexts (run O.convoFile Src.marshalConversation [.post p, .int sort, optV id fi]) ((Entry.moduleIds p).map fun _ => .none) := by
  obtain ⟨name, n, content, ran, items⟩ := O.convo_items p sort fi
  refine ⟨name, n, _, ran, ?_⟩
  show (moduleItems content).filterMap contextOf = _
  rw [items]
  refine filterMap_map_some _ _ _ (fun id => ?_) _
  unfold convoInner
  by_cases h : id = p.tweetId
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]; rfl

/-- The entry of a single post has what `tweet_context_from_post` gives. -/
theorem post_contexts (p : Entry.Post) (sort : Int) (fi : V X) :
    Contexts (run O.postFile Src.marshalPost [.post p, .int sort, fi]) [O.content "tweet_context_from_post" [.post p]] := by
  obtain ⟨id, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f⟩ := p
  cases f <;> exact ⟨_, _, _, rfl, rfl⟩

/-- The marshaller that `make_urt_timeline` takes for a post. A post with ids always gets a conversation, also a root post. -/
theorem picked_faced (p : Entry.Post) (sort : Int) (fi : Option (V X)) :
    Faces ((if Entry.isModule .home p then run O.convoFile Src.marshalConversation else run O.postFile Src.marshalPost)
      [.post p, .int sort, optV _root_.id fi]) (facesOf p) := by
  have m : Entry.isModule .home p = (!p.ancestors.isEmpty || !p.followingRepliedUserIds.isEmpty) := rfl
  cases h : Entry.isModule .home p with
  | true => exact O.convo_faced p sort fi
  | false =>
    rw [m] at h
    have a : p.ancestors = [] := by cases e : p.ancestors <;> simp_all
    have b : p.followingRepliedUserIds.isEmpty = true := by cases e : p.followingRepliedUserIds <;> simp_all
    have : facesOf p = [⟨wrap64 p.tweetId, none⟩] := by simp [facesOf, usersOf, b, Entry.moduleIds, a]
    rw [this]
    exact O.post_faced p sort (optV _root_.id fi)

end Outside

/-! ## The loop -/

/-- **Which row belongs to which item.** Rows keep the order of the items. An item may have none. A post has one, under the ID
that `Entry.renderPost` gives it, and it shows the posts and accounts of `facesOf`. Of the other kinds only the place is said. -/
inductive Own (nonce : Option Nat) : List (Placed X) → List (Row X) → Prop
  | nil : Own nonce [] []
  | none {x xs rows} (other : ∀ p, x.kind ≠ .post p) : Own nonce xs rows → Own nonce (x :: xs) rows
  | other {x xs w rows} (other : ∀ p, x.kind ≠ .post p) : Own nonce xs rows → Own nonce (x :: xs) (w :: rows)
  | post {n p xs w rows} (id : w.id = (Entry.renderPost .home nonce p).id) (faces : facesIn w.content = facesOf p) :
      Own nonce xs rows → Own nonce (⟨n, .post p⟩ :: xs) (w :: rows)

theorem Own.placed {nonce : Option Nat} {xs : List (Placed X)} {rows : List (Row X)} (o : Own nonce xs rows) : ∀ init, Own nonce xs (placeRows init rows) := by
  induction o with
  | nil => exact fun _ => .nil
  | none other _ ih => exact fun init => .none other (ih init)
  | other other _ ih => exact fun init => .other other (ih _)
  | post id faces _ ih => exact fun init => .post id faces (ih _)

namespace Outside
variable (O : Outside X) (deep : Rs → Env X → Res X (V X)) (r : Asked) (items : List (Placed X))

theorem entry_inj {id id' : String} {s s' : Int} {c c' : V X} (h : entryV id s c = entryV id' s' c') : id = id' ∧ s = s' ∧ c = c' := by
  simp only [entryV, V.struct.injEq, List.cons.injEq, Prod.mk.injEq, V.str.injEq, V.int.injEq, true_and, and_true] at h
  exact h

/-- The round of a post, with its accounts. -/
theorem turn_faced (x : Entry.Post) (p : Int) (acts ins : List (V X)) (last : Option String) (wide : (Kind.post x : Kind X).Wide)
    {o : Option (Row X)} {env : Env X} (ran : O.turn deep ⟨p, .post x⟩ (O.readEnv r items acts ins last) = .ok (optV Row.v o) env) :
    ∃ w, o = some w ∧ w.id = (Entry.renderPost .home r.nonce x).id ∧ facesIn w.content = facesOf x := by
  obtain ⟨o', acts', new, ran', sees_, -⟩ := O.turn_post deep r items x p acts ins last wide
  have same : optV Row.v o = optV Row.v o' := by
    have := ran.symm.trans ran'
    injection this
  obtain ⟨id, s, c, e, f⟩ := O.picked_faced x p ((O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country]).map (·.info))
  obtain ⟨id', s', -⟩ : ∃ id', (if Entry.isModule .home x then run O.convoFile Src.marshalConversation else run O.postFile Src.marshalPost)
      [.post x, .int p, optV _root_.id ((O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country]).map (·.info))] = .ok (entryV id' p c) ∧ True := by
    cases m : Entry.isModule .home x with
    | true =>
      obtain ⟨c', e', -⟩ := O.convo_makes x p ((O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country]).map (·.info))
      rw [m] at e
      simp only [ite_true] at e ⊢
      have := e.symm.trans e'
      injection this with this
      obtain ⟨-, -, rfl⟩ := entry_inj this
      exact ⟨_, e', trivial⟩
    | false =>
      obtain ⟨c', e', -⟩ := O.post_makes x p (optV _root_.id ((O.feedback [.post x, .nat r.viewer, .str r.language, optV .str r.country]).map (·.info)))
      rw [m] at e
      simp only [Bool.false_eq_true, ite_false] at e ⊢
      have := e.symm.trans e'
      injection this with this
      obtain ⟨-, -, rfl⟩ := entry_inj this
      exact ⟨_, e', trivial⟩
  obtain ⟨acts'', round⟩ := O.post_round deep r items x p acts ins last id' c s'
  have got := ran.symm.trans round
  injection got with got
  cases o with
  | none => cases got
  | some w =>
    injection got with got
    obtain ⟨-, -, rfl⟩ := entry_inj got
    refine ⟨w, rfl, ?_, f⟩
    cases o' with
    | none => cases same
    | some w' =>
      injection same with same
      obtain ⟨i, -, -⟩ := entry_inj same
      rw [i]
      simp only [item, Entry.renderItem, Option.map_some, Option.some.injEq, Row.sees, sees, Prod.mk.injEq] at sees_
      exact sees_.1

/-- `rounds_run`, with the item of each row. -/
theorem rounds_own (f : V X → Env X → Res X (V X)) (same : ∀ x env, f (Placed.v x) env = O.turn deep x env) (xs : List (Placed X)) :
    ∀ (acts ins : List (V X)) (last : Option String), (∀ x ∈ xs, x.kind.Wide) → ∀ (rows : List (Row X)) (env : Env X),
      eachSome f (xs.map Placed.v) (O.readEnv r items acts ins last) = .ok (rows.map Row.v) env → Own r.nonce xs rows := by
  have inj : ∀ (as bs : List (Row X)), as.map Row.v = bs.map Row.v → as = bs := fun as bs => (List.map_inj_right fun a b h => by
    obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
    obtain ⟨rfl, rfl, rfl⟩ := entry_inj h; rfl).1
  induction xs with
  | nil =>
    intro acts ins last _ rows env ran
    injection ran with ran
    rw [inj rows [] ran.symm]
    exact .nil
  | cons x xs ih =>
    intro acts ins last wide rows env ran
    obtain ⟨o, acts1, new1, turn_, -, -⟩ := O.turned deep r items x acts ins last (wide x (List.mem_cons_self ..))
    have later := ih acts1 (ins ++ new1.map coverV) (match Entry.renderItem .home (Entry.initialSortIndex O.now r.cursor) r.nonce last (O.item x.kind) with
      | some e => if (O.item x.kind).isPost then some e.id else last | none => last) fun y h => wide y (List.mem_cons_of_mem _ h)
    obtain ⟨more, acts2, new2, last2, ran2, -, -⟩ := O.rounds_run deep r items f same xs acts1 (ins ++ new1.map coverV)
      (match Entry.renderItem .home (Entry.initialSortIndex O.now r.cursor) r.nonce last (O.item x.kind) with
        | some e => if (O.item x.kind).isPost then some e.id else last | none => last) fun y h => wide y (List.mem_cons_of_mem _ h)
    have own := later more _ ran2
    simp only [List.map_cons, eachSome, same, turn_, ok_bind] at ran
    erw [ran2] at ran
    simp only [ok_bind] at ran
    cases o with
    | none =>
      simp only [optV_none, elim_none] at ran
      injection ran with ran
      rw [inj rows more ran.symm]
      refine .none (fun p h => ?_) own
      obtain ⟨n, k⟩ := x
      cases h
      obtain ⟨w, e, -⟩ := O.turn_faced deep r items p n acts ins last (wide _ (List.mem_cons_self ..)) turn_
      cases e
    | some w =>
      simp only [optV_some, elim_some] at ran
      injection ran with ran
      rw [inj rows (w :: more) (by rw [List.map_cons]; exact ran.symm)]
      by_cases h : ∃ p, x.kind = .post p
      · obtain ⟨n, k⟩ := x
        obtain ⟨p, rfl⟩ := h
        obtain ⟨w', e, a, b⟩ := O.turn_faced deep r items p n acts ins last (wide _ (List.mem_cons_self ..)) turn_
        cases e
        exact .post a b own
      · exact .other (fun p e => h ⟨p, e⟩) own

/-- `loop_run`, with the item of each row. -/
theorem loop_own (wide : ∀ x ∈ items, x.kind.Wide) (ins : List (V X)) {rows : List (Row X)} {env : Env X}
    (ran : seq O.timelineFile deep loopText (O.readEnv r items [] ins none) = .ok .unit (("entries", .list (rows.map Row.v)) :: env)) : Own r.nonce items rows := by
  obtain ⟨t, text⟩ := loop_text
  obtain ⟨rows', acts, new, last, ran', -, -⟩ := O.rounds_run deep r items
    (fun w env => match bindParams (.cons (.var "feed_item") .nil) [w] with
      | .some bs => (eval O.timelineFile deep loopBody (bs ++ env)).close env.length
      | .none => .stuck) (fun _ _ => rfl) items [] ins none wide
  have own := O.rounds_own deep r items _ (fun _ _ => rfl) items [] ins none wide rows' _ ran'
  rw [text, collect _ _ _ _ _ _ _ (items.map Placed.v) _ rfl] at ran
  erw [ran'] at ran
  injection ran with _ ran
  injection ran with ran _
  injection ran with _ ran
  injection ran with ran
  have : rows' = rows := (List.map_inj_right fun a b h => by
    obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
    obtain ⟨rfl, rfl, rfl⟩ := entry_inj h; rfl).1 ran
  exact this ▸ own

/-- **`make_urt_timeline`, with the item of each entry.** Between the two cursors there is a row for every post, in the order of
the feed, and `Own` says what it shows. The timeline is the one of `timeline_run`. -/
theorem timeline_faces (works : O.Works r items) : ∃ (orders acts : List (V X)) (top bottom : V X) (rows : List (Row X)),
    run O.timelineFile Src.makeUrtTimeline (r.args items) = .ok (responseV (pageOf r.type) orders (top :: rows.map Row.v ++ [bottom]) acts) ∧
      Own r.nonce items rows := by
  obtain ⟨wide, short, room, top, bottom⟩ := works
  obtain ⟨rows, acts, new, last, ran, s, n⟩ := O.loop_run (evalN O.timelineFile 2) r items wide ((O.orders r items).map Order.v)
  have own := O.loop_own (evalN O.timelineFile 2) r items wide _ ran
  generalize e : Entry.renderAll .home (Entry.initialSortIndex O.now r.cursor) r.nonce none (items.map fun x => O.item x.kind) = es at *
  have long : rows.length = es.length := by simpa using congrArg List.length s
  have few : es.length < 2 ^ 63 := by
    have := renderAll_short (Entry.initialSortIndex O.now r.cursor) r.nonce (items.map fun x => O.item x.kind) none
    rw [e, List.length_map] at this
    omega
  have whole := room
  obtain ⟨low, high⟩ := whole
  have sorted := O.sort_run (evalN O.timelineFile 2) r items rows acts ((O.orders r items).map Order.v ++ new.map coverV) last (by omega)
    fun j h => fits_of (by omega)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 top
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 bottom
  have size : ((placeRows (Entry.initialSortIndex O.now r.cursor) rows).map Row.v).length = es.length := by rw [List.length_map, placeRows_length, long]
  obtain ⟨c, d, made, -, -⟩ := O.cursors_make ((placeRows (Entry.initialSortIndex O.now r.cursor) rows).map Row.v) (Entry.initialSortIndex O.now r.cursor)
    (ends rows _) (by rw [size]; exact room) _ _ a b ha (by rw [size]; exact hb)
  obtain ⟨env, done⟩ := O.finish_run (evalN O.timelineFile 2) r items wide _ acts ((O.orders r items).map Order.v ++ new.map coverV) last _ _ made
  have all := O.parts r items _ _ _ _ _ _ _ _ _ (O.start (evalN O.timelineFile 2) r items) ran sorted done
  exact ⟨_, acts, _, _, _, O.run_whole r items all, own.placed _⟩

/-- A response has one list of entries. -/
theorem response_entries {page page' : String} {o o' es es' as as' : List (V X)} (h : responseV page o es as = responseV page' o' es' as') : es = es' := by
  simp only [responseV, V.struct.injEq, List.cons.injEq, Prod.mk.injEq, V.list.injEq, true_and, and_true] at h
  have := (List.append_inj' h.2.1 rfl).2
  simpa using this

end Outside
end OutputProof
