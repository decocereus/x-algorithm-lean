import OutputProof.Marshal

/-! The entry of a conversation, from the text of `convo_marshaller.rs`. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

-- `simp` must not decide an equation of wrapped numbers by computing with them.
attribute [local irreducible] ServerProof.wrap64

variable {X : Type}
namespace Outside
variable (O : Outside X)

def convoFile : World X := O.file
  [("ENTRY_NAMESPACE_TWEET", Src.tweetNamespace), ("ENTRY_NAMESPACE_CONVERSATION", Src.conversationNamespace), ("NUM_INTERMEDIATE_ANCESTORS", Src.intermediateAncestors)]
  (("following_replied_facepile", Src.facepile, O.file [] []) :: O.helpers)

theorem convo_checks : O.convoFile.checks = O.checks := rfl
theorem convo_const (p : String) : O.convoFile.const p =
    match lookup p [("ENTRY_NAMESPACE_TWEET", (.str "tweet" : V X)), ("ENTRY_NAMESPACE_CONVERSATION", (.str "home-conversation" : V X)), ("NUM_INTERMEDIATE_ANCESTORS", (.nat 1 : V X))] with
    | .some c => .some c | .none => if isText p then .some (.str (O.text p)) else .none := by
  by_cases h0 : "ENTRY_NAMESPACE_TWEET" = p
  · subst h0; rfl
  by_cases h1 : "ENTRY_NAMESPACE_CONVERSATION" = p
  · subst h1; rfl
  by_cases h2 : "NUM_INTERMEDIATE_ANCESTORS" = p
  · subst h2; rfl
  simp only [convoFile, file, lookup, h0, h1, h2, ite_false]
theorem convo_call (f : String) (as : List (V X)) : O.convoFile.call f as =
    match lookup f (("following_replied_facepile", Src.facepile, O.file [] []) :: O.helpers) with | .some (r, W) => run W r as | .none => O.reach f as := rfl

theorem facepile_run (p : Entry.Post) : ∃ v, run (O.file [] []) Src.facepile [.post p] = .ok v := by
  unfold Src.facepile
  cases h : p.followingRepliedUserIds with
  | nil => exact ⟨.none, by goes [const_file, fieldOf_post, postV, h, List.map_nil, List.isEmpty_nil]⟩
  | cons a as =>
    goes [const_file, fieldOf_post, postV, h, List.map_cons, List.isEmpty_cons]
    rw [← List.map_cons (f := V.nat), each_map _ V.nat (fun n => .int (wrap64 n)) _ (a :: as) (fun n _ => by goes [])]
    goes [const_file]
    exact ⟨_, rfl⟩

theorem sort_nats (ns : List Nat) : (ns.map (V.nat (X := X))).mergeSort before = (ns.mergeSort (· ≤ ·)).map .nat :=
  (List.map_mergeSort fun a _ b _ => by simp [before, number]).symm

theorem nats_append (as : List Nat) (b : Nat) : as.map (V.nat (X := X)) ++ [.nat b] = (as ++ [b]).map .nat := by simp

def tweetWith (id : Int) (fp frame : V X) : V X :=
  match withField "supplementary_frame" frame (tweetV id fp .none) with
  | .some t => t
  | .none => .unit

theorem tweet_with (id : Int) (fp frame : V X) : withField "supplementary_frame" frame (tweetV id fp .none) = .some (tweetWith id fp frame) := rfl

/-- The post itself has its frame and its feedback. -/
def convoInner (p : Entry.Post) (sort : Int) (fp fi : V X) (id : Nat) : V X := itemOf
  (if id = p.tweetId then (tweetWith (wrap64 id) fp (optV frameNew p.supplementaryFrame)) else tweetV (wrap64 id) fp .none)
  (.some (O.content "post_client_event_info" [.str (O.component [.int p.servedType]), .post p, .int (sort.bmod (2 ^ 32))]))
  (if id = p.tweetId then fi else .none)

def convoItem (p : Entry.Post) (sort : Int) (fp fi : V X) (id : Nat) : V X := .struct "ModuleItem"
  [("entry_id", .str ("tweet" ++ ("-" ++ (toString id ++ "")))), ("item", O.convoInner p sort fp fi id), ("dispensable", .none),
   ("tree_display", .none), ("pill_group", .none)]

theorem tweet_of (i : Int) (fp frame cei fi : V X) : tweetOf (itemOf (tweetWith i fp frame) cei fi) = some i := rfl
theorem tweet_of' (i : Int) (fp ctx cei fi : V X) : tweetOf (itemOf (tweetV i fp ctx) cei fi) = some i := rfl

theorem inner_tweet (p : Entry.Post) (sort : Int) (fp fi : V X) (id : Nat) : tweetOf (O.convoInner p sort fp fi id) = some (wrap64 id) := by
  unfold convoInner
  by_cases h : id = p.tweetId
  · rw [ite_eq_left h]; exact tweet_of _ _ _ _ _
  · rw [ite_eq_right h]; exact tweet_of' _ _ _ _ _

theorem inner_frame (p : Entry.Post) (sort : Int) (fp fi : V X) :
    frameOf (O.convoInner p sort fp fi p.tweetId) = p.supplementaryFrame.map (·.payload) := by
  unfold convoInner
  rw [ite_eq_left rfl]
  cases p.supplementaryFrame <;> rfl

/-- What a module shows whose items are those of `ids`. -/
theorem convo_shows (p : Entry.Post) (sort : Int) (fp fi content : V X) (ids all : List Nat) (last : ids.getLast? = some p.tweetId)
    (items : moduleItems content = (ids.map (O.convoItem p sort fp fi)).filterMap (fieldOf "item"))
    (conversation : conversationOf content = ints (X := X) (.list (all.map fun n => .int (wrap64 n)))) :
    showing (.con "TimelineEntryContent::TimelineModule" content) =
      { tweets := ids.map wrap64, conversation := all.map wrap64, frame := p.supplementaryFrame.map (·.payload) } := by
  have inner : moduleItems content = ids.map (O.convoInner p sort fp fi) := by
    rw [items]
    exact filterMap_map_some (O.convoItem p sort fp fi) (fieldOf "item") (O.convoInner p sort fp fi) (fun _ => rfl) ids
  have show_ : showing (.con "TimelineEntryContent::TimelineModule" content) =
    { tweets := (moduleItems content).filterMap tweetOf, conversation := conversationOf content, frame := (moduleItems content).getLast?.bind frameOf } := rfl
  rw [show_, inner, conversation, ints_map wrap64, List.getLast?_map, last, filterMap_map_some _ _ wrap64 (O.inner_tweet p sort fp fi)]
  congr 1
  exact O.inner_frame p sort fp fi

theorem getLast_filter {α : Type} (q : α → Bool) (as : List α) (a : α) (h : q a = true) : ((as ++ [a]).filter q).getLast? = some a := by
  simp [List.filter_append, h]

/-- The oldest ancestor, the newest one if there are two, and the post. -/
theorem picks (S : List Nat) (h : 1 < S.length) : (List.take 1 (List.take (S.length - 1) S.reverse)).reverse = S.getLast?.toList := by
  rw [List.take_take, Nat.min_eq_left (by omega), ← List.head?_reverse]
  cases S.reverse <;> rfl

set_option hygiene false in
/-- From the list of IDs to the module. -/
macro "convo_tail" : tactic => `(tactic| (
  have last := getLast_filter (fun id => id == p.tweetId || !p.tombstoneAncestorIds.contains id)
  rw [eachKept_map _ V.nat (fun id => id == p.tweetId || !p.tombstoneAncestorIds.contains id) _ _ (fun id _ => by
    goes [convo_call, among_map .nat (.nat id) (fun a => decide (id = a)) (same_nat id)]
    have same_ : (p.tombstoneAncestorIds.any fun a => decide (id = a)) = p.tombstoneAncestorIds.contains id := by
      rw [Bool.eq_iff_iff]; simp
    rw [same_]
    by_cases h : id = p.tweetId <;> simp [h])]
  goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV]
  rw [each_map _ V.nat (convoItem O p sort fp (optV id fi)) _ _ (fun id _ => by
    by_cases h : id = p.tweetId
    · goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h, tweet_with, ServerProof.frameV]
      simp only [convoItem, convoInner, ite_true]
      rfl
    · goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h]
      simp only [convoItem, convoInner, h, ite_false])]
  goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV]
  exact makes_of rfl (by glue) (O.convo_shows p sort fp _ _ _ _ (last _ _ (by simp)) rfl rfl)))

theorem convo_makes (p : Entry.Post) (sort : Int) (fi : Option (V X)) :
    Makes (run O.convoFile Src.marshalConversation [.post p, .int sort, optV id fi]) s!"home-conversation-{p.tweetId}" sort
      { tweets := (Entry.moduleIds p).map wrap64, conversation := ((p.ancestors ++ [p.tweetId]).mergeSort (· ≤ ·)).map wrap64
        frame := p.supplementaryFrame.map (·.payload) } := by
  obtain ⟨fp, facepile⟩ := O.facepile_run p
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
    convo_tail
  · goes [convo_call, convo_const, convo_checks, helpers, fieldOf_post, postV, h, nats_append, sort_nats, facepile, List.map_cons, List.map_nil,
      Option.toList_none]
    convo_tail

end Outside
end OutputProof
