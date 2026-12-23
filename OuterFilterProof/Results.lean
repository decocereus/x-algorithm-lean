import OuterFilterProof.Order

/-!
The three filters: what stays, what goes, and which fields change.
-/
namespace OuterFilter
open ServerProof (FeedItem Item Query)
open ForYou

variable {X : Type} (R : Reads X)

/-! ## Results of the texts -/

theorem adjacent_enough (q : Query X) (cs : List (FeedItem X)) {n : Nat} (h : enough cs ≤ n) : runFilter file R Src.adjacent n q cs = .gives (adjacent R q cs) := by
  rw [adjacent_run]
  unfold adjacent
  cases e : cs.isEmpty
  · cases e' : q.servedIds.isEmpty
    · obtain ⟨s, hs⟩ := settle_enough R q.servedIds cs
      have len := (settle_perm R _ _ hs).length_eq
      rw [List.length_append] at len
      have a : (s.items.reverse.takeWhile (isAd R)).length ≤ s.items.length := by rw [← List.length_reverse (as := s.items)]; exact (List.takeWhile_sublist _).length_le
      have b : ((s.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R)).length ≤ s.items.length := by
        refine Nat.le_trans (List.takeWhile_sublist _).length_le ?_
        rw [List.length_reverse, ← List.length_reverse (as := s.items)]; exact (List.dropWhile_sublist _).length_le
      unfold enough at h hs
      simp only [Bool.or_false, Bool.false_eq_true, ite_false, settle_more R _ h hs, show enough cs = 2 * cs.length + 1 from rfl, hs, Option.map_some, Option.getD_some]
      rw [ite_eq_left (.inr ⟨by omega, by omega⟩)]
    · rfl
  · obtain rfl : cs = [] := List.isEmpty_iff.1 e
    simp only [Bool.true_or, ite_true]
    split
    · rfl
    · rfl

/-- With any number of rounds the text runs out of them, or gives this. It does not panic. -/
theorem adjacent_text (n : Nat) (q : Query X) (cs : List (FeedItem X)) :
    runFilter file R Src.adjacent n q cs = .tired ∨ runFilter file R Src.adjacent n q cs = .gives (adjacent R q cs) := by
  rcases Nat.le_total (enough cs) n with h | h
  · exact .inr (adjacent_enough R q cs h)
  · have full := adjacent_enough R q cs (Nat.le_refl _)
    rw [adjacent_run] at full ⊢
    split at full
    · next e => rw [ite_eq_left e]; exact .inr full
    · next e =>
      rw [ite_eq_right e]
      rcases f : settle R q.servedIds n cs with _ | s
      · exact .inl rfl
      · rw [settle_more R _ h f] at full
        simp only at full ⊢
        split
        · next g =>
          right
          rw [ite_eq_left (by rcases g with g | ⟨g, g'⟩; exact .inl g; exact .inr ⟨by omega, by omega⟩)] at full
          exact full
        · exact .inl rfl

/-! ## Laws of `adjacent` -/

/-- No law here looks at a position. -/
theorem touch_at (served : List Nat) (a b : FeedItem X) (m n : Int) : touch R served { a with position := m } { b with position := n } = touch R served a b := rfl
theorem isAd_at (a : FeedItem X) (m : Int) : isAd R { a with position := m } = isAd R a := rfl

theorem numbered_items (xs : List (FeedItem X)) : (numbered xs).map (·.item) = xs.map (·.item) := by
  refine List.ext_getElem? fun i => ?_
  unfold numbered
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some x => simp only [Option.map_some]
theorem numbered_at (xs : List (FeedItem X)) (i : Nat) : (numbered xs)[i]? = xs[i]?.map fun x => { x with position := i32 i } := List.getElem?_mapIdx ..

theorem trim_perm (xs : List (FeedItem X)) : ((trim R xs).1 ++ (trim R xs).2).Perm xs := by
  unfold trim
  simp only
  refine List.perm_append_comm.trans ?_
  rw [List.append_assoc, List.takeWhile_append_dropWhile]
  refine List.perm_append_comm.trans ?_
  rw [show xs.reverse.takeWhile (isAd R) = (xs.reverse.takeWhile (isAd R)) from rfl]
  refine ((List.reverse_perm _).append (List.Perm.refl _)).trans ?_
  refine List.perm_append_comm.trans ?_
  rw [List.takeWhile_append_dropWhile]
  exact List.reverse_perm _

/-- What is left lies in one piece in the feed. -/
theorem trim_infix (xs : List (FeedItem X)) : ∃ a b, xs = a ++ ((trim R xs).1 ++ b) := by
  refine ⟨((xs.reverse.dropWhile (isAd R)).reverse).takeWhile (isAd R), (xs.reverse.takeWhile (isAd R)).reverse, ?_⟩
  unfold trim
  simp only
  rw [← List.append_assoc, List.takeWhile_append_dropWhile, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

theorem trim_ads (xs : List (FeedItem X)) : ∀ a ∈ (trim R xs).2, isAd R a = true := by
  intro a m
  unfold trim at m
  rcases List.mem_append.1 m with m | m <;> exact List.all_eq_true.1 List.all_takeWhile a m

/-- The two possible outcomes. -/
theorem adjacent_cases (q : Query X) (cs : List (FeedItem X)) : (adjacent R q cs = (cs, []) ∧ Calm R q.servedIds cs) ∨
    ∃ s xs gone, settle R q.servedIds (enough cs) cs = some s ∧ adjacent R q cs = (numbered xs, s.dropped ++ gone) ∧
      ((xs = s.items ∧ gone = [] ∧ s.dropped = [] ∧ s.swapped = true) ∨ (xs = (trim R s.items).1 ∧ gone = (trim R s.items).2 ∧ s.dropped ≠ [])) := by
  unfold adjacent
  split
  · next e =>
    left
    refine ⟨rfl, ?_⟩
    intro i a b _ _
    have none_ (x : FeedItem X) : isServed q.servedIds x = false := by
      rw [List.isEmpty_iff.1 e]; unfold isServed; cases postOf x <;> rfl
    unfold touch; rw [none_, none_, Bool.and_false, Bool.false_and]; rfl
  · obtain ⟨s, hs⟩ := settle_enough R q.servedIds cs
    simp only [hs, Option.map_some, Option.getD_some]
    unfold finish
    by_cases d : s.dropped = []
    · cases w : s.swapped
      · left
        have same := settle_same R _ _ hs w d
        refine ⟨?_, same ▸ settle_calm R _ _ hs⟩
        simp only [d, List.isEmpty_nil, ite_true, List.append_nil, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, same]
      · right
        refine ⟨s, s.items, [], hs ▸ rfl, ?_, .inl ⟨rfl, rfl, d, w⟩⟩
        simp only [d, List.isEmpty_nil, ite_true, List.append_nil, Bool.true_or]
    · right
      have z : s.dropped.isEmpty = false := by cases h : s.dropped with | nil => exact absurd h d | cons _ _ => rfl
      have z' (l) : (s.dropped ++ l).isEmpty = false := by cases h : s.dropped with | nil => exact absurd h d | cons _ _ => rfl
      refine ⟨s, (trim R s.items).1, (trim R s.items).2, hs ▸ rfl, ?_, .inr ⟨rfl, rfl, d⟩⟩
      simp only [z, z', Bool.false_eq_true, ite_false, Bool.not_false, Bool.or_true, ite_true]

/-- Lift a law of whole feeds to `adjacent`. -/
theorem adjacent_perm (q : Query X) (cs : List (FeedItem X)) : ((adjacent R q cs).1.map (·.item) ++ (adjacent R q cs).2.map (·.item)).Perm (cs.map (·.item)) := by
  rcases adjacent_cases R q cs with ⟨e, _⟩ | ⟨s, xs, gone, hs, e, how⟩
  · rw [e]; simp only [List.map_nil, List.append_nil]; exact List.Perm.refl _
  · rw [e, numbered_items, ← List.map_append]
    refine List.Perm.map _ (List.Perm.trans ?_ (settle_perm R _ _ hs))
    rcases how with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [List.append_nil]
    · refine List.Perm.trans ?_ ((trim_perm R s.items).append_right _)
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left _

/-- **Only ads go**, and they go as they came, position included. -/
theorem adjacent_gone (q : Query X) (cs : List (FeedItem X)) : ∀ a ∈ (adjacent R q cs).2, a ∈ cs ∧ isAd R a = true := by
  intro a m
  rcases adjacent_cases R q cs with ⟨e, _⟩ | ⟨s, xs, gone, hs, e, how⟩
  · rw [e] at m; cases m
  · rw [e] at m
    have all := settle_perm R _ _ hs
    rcases List.mem_append.1 m with m | m
    · exact ⟨all.mem_iff.1 (List.mem_append_right _ m), settle_ads R _ _ hs a m⟩
    · rcases how with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · cases m
      · exact ⟨all.mem_iff.1 (List.mem_append_left _ ((trim_perm R s.items).mem_iff.1 (List.mem_append_right _ m))), trim_ads R _ a m⟩

/-- **No post is lost, added or changed.** Each one stays as often as it was there. -/
theorem adjacent_posts (q : Query X) (cs : List (FeedItem X)) : ((adjacent R q cs).1.filterMap postOf).Perm (cs.filterMap postOf) := by
  let f : Item X → Option Entry.Post := fun | .post p => some p | _ => none
  have by_item (l : List (FeedItem X)) : (l.map (·.item)).filterMap f = l.filterMap postOf := by rw [List.filterMap_map]; rfl
  have p := (adjacent_perm R q cs).filterMap f
  rw [List.filterMap_append, by_item, by_item, by_item] at p
  have none_ : (adjacent R q cs).2.filterMap postOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a m
    have ad := (adjacent_gone R q cs a m).2
    rcases h : postOf a with _ | p
    · rfl
    · rw [post_no_ad R h] at ad; cases ad
  rwa [none_, List.append_nil] at p

/-- **Positions.** The feed is as it was, or each item gets the number of its place. -/
theorem adjacent_positions (q : Query X) (cs : List (FeedItem X)) : adjacent R q cs = (cs, []) ∨
    ∀ (i : Nat) (x : FeedItem X), (adjacent R q cs).1[i]? = some x → x.position = i32 i := by
  rcases adjacent_cases R q cs with ⟨e, _⟩ | ⟨s, xs, gone, hs, e, how⟩
  · exact .inl e
  · right
    intro i x h
    rw [e, numbered_at] at h
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-- A filter on the data of items. -/
theorem filter_items (g : Item X → Bool) (l : List (FeedItem X)) : (l.filter fun i => g i.item).map (·.item) = (l.map (·.item)).filter g := by
  rw [List.filter_map]; rfl

/-- **Order.** Served posts and other items that are no ads stay in order, and all of them stay. The ads that stay keep their places among them.
Only posts that were not served before can move. -/
theorem adjacent_order (q : Query X) (cs : List (FeedItem X)) :
    (((adjacent R q cs).1.filter (still q.servedIds)).map (·.item)).Sublist ((cs.filter (still q.servedIds)).map (·.item)) ∧
    ((adjacent R q cs).1.filter fun i => still q.servedIds i && !isAd R i).map (·.item) = (cs.filter fun i => still q.servedIds i && !isAd R i).map (·.item) := by
  let st : Item X → Bool := fun i => still q.servedIds ⟨0, i⟩
  let ad : Item X → Bool := fun i => isAd R ⟨0, i⟩
  have a (l : List (FeedItem X)) : (l.filter (still q.servedIds)).map (·.item) = (l.map (·.item)).filter st := filter_items st l
  have b (l : List (FeedItem X)) : (l.filter fun i => still q.servedIds i && !isAd R i).map (·.item) = (l.map (·.item)).filter fun i => st i && !ad i :=
    filter_items (fun i => st i && !ad i) l
  rcases adjacent_cases R q cs with ⟨e, _⟩ | ⟨s, xs, gone, hs, e, how⟩
  · rw [e]; exact ⟨List.Sublist.refl _, rfl⟩
  · have o := settle_order R _ _ hs
    rw [e, a, b, numbered_items, ← a, ← b]
    rcases how with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨o.1.map _, by rw [o.2]⟩
    · have back : (xs' : List (FeedItem X)) → (h : ∀ z ∈ xs', isAd R z = true) → xs'.filter (fun i => still q.servedIds i && !isAd R i) = [] := fun xs' h => by
        rw [List.filter_eq_nil_iff]; intro z m; rw [h z m]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
      constructor
      · refine List.Sublist.trans ?_ (o.1.map _)
        exact (((List.dropWhile_sublist _).trans (by
          have := (List.dropWhile_sublist (isAd R) (l := s.items.reverse)).reverse
          rwa [List.reverse_reverse] at this)).filter _).map _
      · rw [← o.2]
        congr 1
        have whole : s.items = (s.items.reverse.dropWhile (isAd R)).reverse.takeWhile (isAd R) ++ ((trim R s.items).1 ++ (s.items.reverse.takeWhile (isAd R)).reverse) := by
          unfold trim
          simp only
          rw [← List.append_assoc, List.takeWhile_append_dropWhile, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
        conv => rhs; rw [whole]
        rw [List.filter_append, List.filter_append, back _ fun z m => List.all_eq_true.1 List.all_takeWhile z m,
          back _ fun z m => List.all_eq_true.1 List.all_takeWhile z (List.mem_reverse.1 m), List.nil_append, List.append_nil]

/-- **No ad stays next to a post that was served before.** -/
theorem adjacent_calm (q : Query X) (cs : List (FeedItem X)) : Calm R q.servedIds (adjacent R q cs).1 := by
  rcases adjacent_cases R q cs with ⟨e, h⟩ | ⟨s, xs, gone, hs, e, how⟩
  · rw [e]; exact h
  · have c := settle_calm R _ _ hs
    have inner : Calm R q.servedIds xs := by
      rcases how with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact c
      · obtain ⟨l, r, w⟩ := trim_infix R s.items
        intro i a b ha hb
        have lt := (List.getElem?_eq_some_iff.1 hb).1
        refine c (l.length + i) a b ?_ ?_
        · rw [w, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]; exact ha
        · rw [w, List.getElem?_append_right (by omega), show l.length + i + 1 - l.length = i + 1 by omega, List.getElem?_append_left lt]; exact hb
    rw [e]
    intro i a b ha hb
    have ha := (numbered_at xs i).symm.trans ha
    have hb := (numbered_at xs (i+1)).symm.trans hb
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [touch_at]; exact inner i a' b' ha' hb'

theorem head_dropWhile {α : Type} (p : α → Bool) (l : List α) : ∀ a, (l.dropWhile p).head? = some a → p a = false := by
  induction l with
  | nil => intro a h; cases h
  | cons b l ih =>
    intro a h
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih a h
    · next n => cases h; exact Bool.eq_false_iff.2 n

/-- **If an ad went, the feed neither starts nor ends with one.** -/
theorem adjacent_ends (q : Query X) (cs : List (FeedItem X)) (h : (adjacent R q cs).2 ≠ []) :
    (∀ a, (adjacent R q cs).1.head? = some a → isAd R a = false) ∧ ∀ a, (adjacent R q cs).1.getLast? = some a → isAd R a = false := by
  rcases adjacent_cases R q cs with ⟨e, _⟩ | ⟨s, xs, gone, hs, e, how⟩
  · rw [e] at h; exact absurd rfl h
  · rcases how with ⟨_, rfl, d, _⟩ | ⟨rfl, _⟩
    · rw [e, d] at h; exact absurd rfl h
    · have hd := head_dropWhile (isAd R) (s.items.reverse.dropWhile (isAd R)).reverse
      have lst : ∀ a, (trim R s.items).1.getLast? = some a → isAd R a = false := by
        intro a m
        refine head_dropWhile (isAd R) s.items.reverse a ?_
        rw [← List.getLast?_reverse]
        have w := (List.takeWhile_append_dropWhile (p := isAd R) (l := (s.items.reverse.dropWhile (isAd R)).reverse))
        rw [← w, List.getLast?_append]
        rw [show ((s.items.reverse.dropWhile (isAd R)).reverse.dropWhile (isAd R)).getLast? = some a from m]; rfl
      constructor
      · intro a m
        rw [e, List.head?_eq_getElem?] at m
        have m := (numbered_at _ 0).symm.trans m
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 m
        rw [isAd_at]; exact hd b (by rw [List.head?_eq_getElem?]; exact hb)
      · intro a m
        have len : (numbered (trim R s.items).1).length = (trim R s.items).1.length := List.length_mapIdx
        rw [e, List.getLast?_eq_getElem?, len] at m
        have m := (numbered_at _ _).symm.trans m
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 m
        rw [isAd_at]; exact lst b (by rw [List.getLast?_eq_getElem?]; exact hb)

/-- **Every item that stays has the payload of an item that came.** Only its position may be new. -/
theorem adjacent_payload (q : Query X) (cs : List (FeedItem X)) : ∀ x ∈ (adjacent R q cs).1, ∃ y ∈ cs, y.item = x.item := by
  intro x m
  have a := (adjacent_perm R q cs).mem_iff.1 (List.mem_append_left _ (List.mem_map_of_mem m))
  exact List.mem_map.1 a

theorem first_none (served : List Nat) (xs : List (FeedItem X)) (h : ∀ i ∈ xs, isServed served i = false) : ∀ (ys : List (FeedItem X)) (i : Nat), firstFrom R served xs ys i = none
  | [], _ => rfl
  | y :: ys, i => by
    have at_ (j : Nat) : xs[j]?.any (isServed served) = false := by
      cases e : xs[j]? with
      | none => rfl
      | some z => exact h z (List.mem_of_getElem? e)
    have above : (before xs i).any (isServed served) = false := by unfold before; split; exact at_ _; rfl
    unfold firstFrom
    rw [above, at_, first_none served xs h ys (i+1)]
    simp only [Bool.false_eq_true, ite_false, ite_self]

/-- **With no served post in the choice the filter changes nothing**, positions included. -/
theorem adjacent_idle (q : Query X) (cs : List (FeedItem X)) (h : ∀ i ∈ cs, isServed q.servedIds i = false) : adjacent R q cs = (cs, []) := by
  have r : round R q.servedIds cs = none := by unfold round; rw [first_none R _ _ h]; rfl
  have s : settle R q.servedIds (enough cs) cs = some ⟨cs, [], false⟩ := by unfold enough settle; rw [r]
  unfold adjacent
  rw [s]
  split <;> rfl

/-! ## Laws of the first two filters -/

/-- Both keep whole items in order, and what they take out is the rest. -/
theorem split_perm (p : FeedItem X → Bool) (cs : List (FeedItem X)) : (cs.filter p ++ cs.filter (!p ·)).Perm cs := List.filter_append_perm p cs

theorem organic_keeps (cs : List (FeedItem X)) : (organic R cs).1.Sublist cs ∧ ((organic R cs).1 ++ (organic R cs).2).Perm cs := ⟨List.filter_sublist, split_perm _ cs⟩
theorem push_keeps (q : Query X) (cs : List (FeedItem X)) : (push_ q cs).1.Sublist cs ∧ ((push_ q cs).1 ++ (push_ q cs).2).Perm cs := ⟨List.filter_sublist, split_perm _ cs⟩

/-- `u` is a user behind the organic post `p`: its author, the author of the post that it reposts, or the author of an ancestor. -/
def Behind (p : Entry.Post) (u : Nat) : Prop := u ≠ 0 ∧ (u = p.authorId ∨ u = p.retweetedUserId ∨ u ∈ p.ancestorUsers)

theorem authors_iff (cs : List (FeedItem X)) (u : Nat) : u ∈ organicAuthors cs ↔ ∃ i ∈ cs, ∃ p, i.item = .post p ∧ Behind p u := by
  unfold organicAuthors Behind
  simp only [List.mem_filter, List.mem_flatMap, List.mem_filterMap, decide_eq_true_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  constructor
  · rintro ⟨⟨p, ⟨i, mi, hp⟩, w⟩, pos⟩
    refine ⟨i, mi, p, ?_, by omega, w⟩
    unfold postOf at hp
    split at hp
    · next h => injection hp with hp; rw [h, hp]
    · cases hp
  · rintro ⟨i, mi, p, hp, pos, w⟩
    exact ⟨⟨p, ⟨i, mi, by unfold postOf; rw [hp]⟩, w⟩, by omega⟩

/-- **`OrganicSameAuthorAdFilter` takes out exactly the ads whose author is behind an organic post of the same list.** A post never goes. -/
theorem organic_gone (cs : List (FeedItem X)) (i : FeedItem X) : i ∈ (organic R cs).2 ↔
    i ∈ cs ∧ ∃ x a, adOf R i = some (x, a) ∧ isU64 a.author = true ∧ ∃ j ∈ cs, ∃ p, j.item = .post p ∧ Behind p a.author.toNat := by
  unfold organic freshAuthor
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  rcases adOf R i with _ | ⟨x, a⟩
  · simp
  · simp only [Bool.not_not, Bool.and_eq_true, List.contains_iff_mem, authors_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => ⟨x, a, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h

/-- **`PushToHomeDedupFilter` takes out exactly the pushed post and its reposts.** An ad never goes, nor a post that quotes or answers the pushed one. -/
theorem push_gone (q : Query X) {id : Nat} (on : q.pushToHomePostId = some id) (cs : List (FeedItem X)) (i : FeedItem X) : i ∈ (push_ q cs).2 ↔
    i ∈ cs ∧ ∃ p, i.item = .post p ∧ (p.tweetId = id ∨ p.retweetedTweetId = id) := by
  have e : pushId q = id := by unfold pushId; rw [on]; rfl
  unfold push_ notPushed
  rw [List.mem_filter, e]
  refine and_congr_right fun _ => ?_
  obtain ⟨at_, item⟩ := i
  cases item with
  | post p =>
    simp only [postOf, Item.post.injEq, exists_eq_left']
    by_cases a : p.tweetId = id <;> by_cases b : p.retweetedTweetId = id <;> simp [a, b]
  | _ => simp [postOf]

/-- **An ad whose author is unknown stays.** 0 and negative numbers stand for no account. -/
theorem unknown_author {i : FeedItem X} {x : X} {a : Ad} (ad : adOf R i = some (x, a)) (none_ : a.author ≤ 0) (cs : List (FeedItem X)) : i ∉ (organic R cs).2 := by
  rw [organic_gone]
  rintro ⟨-, x', a', e, u, _, _, _, _, nz, -⟩
  rw [ad] at e
  injection e with e
  injection e with _ e
  subst e
  unfold isU64 at u
  have := of_decide_eq_true u
  omega

/-- **The ID 0 would take out every post that is no repost**, as `retweeted_tweet_id` is 0 there. The server never asks for that: `non_zero` turns 0 into no ID, and then the filter is off. -/
theorem zero_id (q : Query X) (zero : q.pushToHomePostId = some 0) (cs : List (FeedItem X)) {i : FeedItem X} {p : Entry.Post} (m : i ∈ cs) (post : i.item = .post p)
    (own : p.retweetedTweetId = 0) : i ∈ (push_ q cs).2 := (push_gone q zero cs i).2 ⟨m, p, post, .inr own⟩
theorem zero_never_sent (n : Nat) : Entry.nonZero n ≠ some 0 := by
  unfold Entry.nonZero; split
  · exact fun h => by cases h
  · next h => exact fun e => h (Option.some.inj e)

end OuterFilter
